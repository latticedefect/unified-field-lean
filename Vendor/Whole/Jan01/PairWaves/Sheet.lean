import Vendor.Whole.Dec30.WaysJoins.WaveSpeed

/-!
# The two shapes of a gravitational wave along an axis of the lattice, each with its own exact equation

On the lattice with 24 ways take a field of lengths that changes with the time and with one axis `z` of space, and is the same all over each layer. The symmetry of the other two axes parts its strains into two shapes that do not mix.

* **`cross_curv`**: the slanted shape `×`, lengths `± g` on the ways `± x ± y`. The curvature of the lattice, the rule of 29 lengths, is `2 g − ½ (g(t+1) + g(t−1) + g(z+1) + g(z−1))`, for every `g`: the plain wave equation of the square grid of `t` and `z`.
* **`plus_curv`**: the straight shape `+`, lengths `± a` on the ways `± t ± x`, `± t ± y` and `± b` on `± z ± x`, `± z ± y`: two numbers that pull each other.

Nothing is approximated, and no wave is put in.

**Triviality check.** Two tables of whole numbers over the 24 ways (`cross_table`, `plus_table_a`, `plus_table_b`), of a few thousand terms each.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open RH.ThesisDirac RH.WaysJoins
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. The two shapes -/

/-- The sign of a way in the slanted shape: `v₁ v₂` on the four ways `± x ± y`. -/
def sgX (v : V4) : ℤ := if v 0 = 0 ∧ v 3 = 0 then v 1 * v 2 else 0

/-- The sign of a way in time and `x` or `y`, in the straight shape. -/
def sgA (v : V4) : ℤ := if v 0 ≠ 0 ∧ v 3 = 0 then v 1 ^ 2 - v 2 ^ 2 else 0

/-- The sign of a way in `z` and `x` or `y`. -/
def sgB (v : V4) : ℤ := if v 3 ≠ 0 ∧ v 0 = 0 then v 1 ^ 2 - v 2 ^ 2 else 0

/-- From which end a way is counted: the lower one. -/
def low (n : ℤ) : ℤ := if n = 1 then 0 else -1

/-- **The slanted shape.** -/
def crossSheet (g : ℤ → ℤ → ℂ) (x v : V4) : ℂ := (sgX v : ℂ) * g (x 0) (x 3)

/-- **The straight shape**: `a t z` on the links from `t` to `t + 1` in the layer `z`, `b t z` on those from `z` to `z + 1` at the time `t`. -/
def plusSheet (a b : ℤ → ℤ → ℂ) (x v : V4) : ℂ := (sgA v : ℂ) * a (x 0 + low (v 0)) (x 3) + (sgB v : ℂ) * b (x 0) (x 3 + low (v 3))

theorem sgX_neg : ∀ v ∈ ways, sgX (-v) = sgX v := by decide +kernel
theorem sgX_still : ∀ v ∈ ways, sgX v ≠ 0 → v 0 = 0 ∧ v 3 = 0 := by decide +kernel
theorem sgA_neg : ∀ v ∈ ways, sgA (-v) = sgA v ∧ (sgA v ≠ 0 → v 3 = 0 ∧ v 0 + low (-v 0) = low (v 0)) := by decide +kernel
theorem sgB_neg : ∀ v ∈ ways, sgB (-v) = sgB v ∧ (sgB v ≠ 0 → v 0 = 0 ∧ v 3 + low (-v 3) = low (v 3)) := by decide +kernel

/-- Both are the same from either end, as lengths are. -/
theorem crossSheet_back (g : ℤ → ℤ → ℂ) : BothWays (crossSheet g) := fun x v hv => by
  rw [crossSheet, crossSheet, sgX_neg v hv]
  by_cases h : sgX v = 0
  · rw [h]; simp
  · obtain ⟨h0, h3⟩ := sgX_still v hv h
    rw [Pi.add_apply, Pi.add_apply, h0, h3, add_zero, add_zero]

theorem plusSheet_back (a b : ℤ → ℤ → ℂ) : BothWays (plusSheet a b) := fun x v hv => by
  obtain ⟨ha, ha'⟩ := sgA_neg v hv
  obtain ⟨hb, hb'⟩ := sgB_neg v hv
  rw [plusSheet, plusSheet, ha, hb]
  congr 1
  · by_cases h : sgA v = 0
    · rw [h]; simp
    · obtain ⟨h3, h0⟩ := ha' h
      rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, h3, add_zero, add_assoc, h0]
  · by_cases h : sgB v = 0
    · rw [h]; simp
    · obtain ⟨h0, h3⟩ := hb' h
      rw [Pi.add_apply, Pi.add_apply, Pi.neg_apply, h0, add_zero, add_assoc, h3]

/-! ## 2. Collecting by place -/

/-- The places near the origin, in time and height. -/
def box2 : Finset (ℤ × ℤ) := Finset.Icc (-2) 2 ×ˢ Finset.Icc (-2) 2

/-- A sum over links is a sum over the places near by. -/
theorem by_place {ι : Type*} (S : Finset ι) (c : ι → ℤ) (k : ι → ℤ × ℤ) (G : ℤ × ℤ → ℂ) (hk : ∀ e ∈ S, k e ∈ box2) :
    ∑ e ∈ S, (c e : ℂ) * G (k e) = ∑ o ∈ box2, ((∑ e ∈ S with k e = o, c e : ℤ) : ℂ) * G o := by
  rw [← Finset.sum_fiberwise_of_maps_to hk]
  refine Finset.sum_congr rfl fun o _ => ?_
  push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e he => by rw [(Finset.mem_filter.1 he).2]

/-- The whole numbers of a shape at one place: what the ways of the site and the ways across give. -/
def gather (s : V4 → ℤ) (k : V4 → V4 → ℤ × ℤ) (v : V4) (o : ℤ × ℤ) : ℤ := (∑ w ∈ ways with k 0 w = o, spoke v w * s w) + ∑ p ∈ corners with k p.1 (p.2 - p.1) = o, rim v p * s (p.2 - p.1)

theorem curv_by_place (s : V4 → ℤ) (k : V4 → V4 → ℤ × ℤ) (G : ℤ × ℤ → ℂ) (v : V4) (h1 : ∀ w ∈ ways, k 0 w ∈ box2) (h2 : ∀ p ∈ corners, k p.1 (p.2 - p.1) ∈ box2) :
    (∑ w ∈ ways, (spoke v w : ℂ) * ((s w : ℂ) * G (k 0 w)) + ∑ p ∈ corners, (rim v p : ℂ) * ((s (p.2 - p.1) : ℂ) * G (k p.1 (p.2 - p.1)))) = ∑ o ∈ box2, (gather s k v o : ℂ) * G o := by
  have a := by_place ways (fun w => spoke v w * s w) (fun w => k 0 w) G h1
  have b := by_place corners (fun p => rim v p * s (p.2 - p.1)) (fun p => k p.1 (p.2 - p.1)) G h2
  have a' : ∑ w ∈ ways, (spoke v w : ℂ) * ((s w : ℂ) * G (k 0 w)) = ∑ w ∈ ways, ((spoke v w * s w : ℤ) : ℂ) * G (k 0 w) := Finset.sum_congr rfl fun w _ => by push_cast; ring
  have b' : ∑ p ∈ corners, (rim v p : ℂ) * ((s (p.2 - p.1) : ℂ) * G (k p.1 (p.2 - p.1))) = ∑ p ∈ corners, ((rim v p * s (p.2 - p.1) : ℤ) : ℂ) * G (k p.1 (p.2 - p.1)) := Finset.sum_congr rfl fun p _ => by push_cast; ring
  rw [a', b', a, b, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun o _ => by rw [gather]; push_cast; ring

/-- A sum over the near places with few numbers that are not 0. -/
theorem few (n : ℤ × ℤ → ℤ) (G : ℤ × ℤ → ℂ) (L : List ((ℤ × ℤ) × ℤ)) (h : ∀ o ∈ box2, n o = (L.map fun e => if e.1 = o then e.2 else 0).sum) (hL : ∀ e ∈ L, e.1 ∈ box2) :
    ∑ o ∈ box2, (n o : ℂ) * G o = (L.map fun e => (e.2 : ℂ) * G e.1).sum := by
  rw [Finset.sum_congr rfl fun o ho => by rw [h o ho]]
  clear h
  induction L with
  | nil => simp
  | cons e L ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
    rw [ih fun e' he' => hL e' (List.mem_cons_of_mem _ he')]
    congr 1
    rw [Finset.sum_eq_single e.1 (fun o _ ho => by rw [if_neg (Ne.symm ho)]; simp) (fun hn => absurd (hL e List.mem_cons_self) hn), if_pos rfl]

/-! ## 3. The slanted shape -/

/-- Where a link of the slanted shape reads its number. -/
def atX (p _w : V4) : ℤ × ℤ := (p 0, p 3)

def starX (s : ℤ) : List ((ℤ × ℤ) × ℤ) := [((0, 0), 8 * s), ((1, 0), -2 * s), ((-1, 0), -2 * s), ((0, 1), -2 * s), ((0, -1), -2 * s)]

theorem cross_table : ∀ v ∈ ways, ∀ o ∈ box2, gather sgX atX v o = ((starX (sgX v)).map fun e => if e.1 = o then e.2 else 0).sum := by decide +kernel

theorem near_X : (∀ w ∈ ways, atX 0 w ∈ box2) ∧ (∀ p ∈ corners, atX p.1 (p.2 - p.1) ∈ box2) ∧ ∀ v ∈ ways, ∀ e ∈ starX (sgX v), e.1 ∈ box2 := by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The curvature of the slanted shape is the wave equation of the square grid**, exactly and for every `g`. -/
theorem cross_curv (g : ℤ → ℤ → ℂ) (x : V4) {v : V4} (hv : v ∈ ways) :
    curvC (crossSheet g) x v = crossSheet (fun t z => 2 * g t z - 1 / 2 * (g (t + 1) z + g (t - 1) z + g t (z + 1) + g t (z - 1))) x v := by
  let G : ℤ × ℤ → ℂ := fun o => g (x 0 + o.1) (x 3 + o.2)
  have e0 : ∀ w, crossSheet g x w = (sgX w : ℂ) * G (atX 0 w) := fun w => by simp [crossSheet, G, atX]
  have e1 : ∀ p w : V4, crossSheet g (x + p) w = (sgX w : ℂ) * G (atX p w) := fun p w => by simp [crossSheet, G, atX]
  rw [curvC]; simp only [e0, e1]
  rw [curv_by_place sgX atX G v near_X.1 near_X.2.1, few _ G (starX (sgX v)) (cross_table v hv) (near_X.2.2 v hv)]
  simp only [starX, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, G, crossSheet]
  push_cast
  simp only [add_zero, ← sub_eq_add_neg]
  ring

/-! ## 4. The straight shape -/

def atA (p w : V4) : ℤ × ℤ := (p 0 + low (w 0), p 3)
def atB (p w : V4) : ℤ × ℤ := (p 0, p 3 + low (w 3))

/-- What the links in time give: to a link in time, and to a link in height. -/
def starA (v : V4) : List ((ℤ × ℤ) × ℤ) := [((low (v 0), 0), 20 * sgA v), ((low (v 0), 1), 2 * sgA v), ((low (v 0), -1), 2 * sgA v), ((-1, low (v 3)), -6 * sgB v), ((-1, low (v 3) + 1), -6 * sgB v), ((0, low (v 3)), -6 * sgB v), ((0, low (v 3) + 1), -6 * sgB v)]

/-- What the links in height give. -/
def starB (v : V4) : List ((ℤ × ℤ) × ℤ) := [((low (v 0), -1), -6 * sgA v), ((low (v 0), 0), -6 * sgA v), ((low (v 0) + 1, -1), -6 * sgA v), ((low (v 0) + 1, 0), -6 * sgA v), ((0, low (v 3)), 20 * sgB v), ((1, low (v 3)), 2 * sgB v), ((-1, low (v 3)), 2 * sgB v)]

theorem plus_table_a : ∀ v ∈ ways, ∀ o ∈ box2, gather sgA atA v o = ((starA v).map fun e => if e.1 = o then e.2 else 0).sum := by decide +kernel

theorem plus_table_b : ∀ v ∈ ways, ∀ o ∈ box2, gather sgB atB v o = ((starB v).map fun e => if e.1 = o then e.2 else 0).sum := by decide +kernel

theorem near_A : (∀ w ∈ ways, atA 0 w ∈ box2) ∧ (∀ p ∈ corners, atA p.1 (p.2 - p.1) ∈ box2) ∧ ∀ v ∈ ways, ∀ e ∈ starA v, e.1 ∈ box2 := by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
theorem near_B : (∀ w ∈ ways, atB 0 w ∈ box2) ∧ (∀ p ∈ corners, atB p.1 (p.2 - p.1) ∈ box2) ∧ ∀ v ∈ ways, ∀ e ∈ starB v, e.1 ∈ box2 := by refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- **The curvature of the straight shape**, exactly and for all `a`, `b`: each of the two numbers pulls itself, and the four of the other kind next to it pull back. -/
theorem plus_curv (a b : ℤ → ℤ → ℂ) (x : V4) {v : V4} (hv : v ∈ ways) :
    curvC (plusSheet a b) x v = plusSheet (fun t z => 5 * a t z + 1 / 2 * (a t (z + 1) + a t (z - 1)) - 3 / 2 * (b t (z - 1) + b t z + b (t + 1) (z - 1) + b (t + 1) z))
      (fun t z => 5 * b t z + 1 / 2 * (b (t + 1) z + b (t - 1) z) - 3 / 2 * (a (t - 1) z + a (t - 1) (z + 1) + a t z + a t (z + 1))) x v := by
  let A : ℤ × ℤ → ℂ := fun o => a (x 0 + o.1) (x 3 + o.2)
  let B : ℤ × ℤ → ℂ := fun o => b (x 0 + o.1) (x 3 + o.2)
  have e1 : ∀ p w : V4, plusSheet a b (x + p) w = (sgA w : ℂ) * A (atA p w) + (sgB w : ℂ) * B (atB p w) := fun p w => by simp [plusSheet, A, B, atA, atB, add_assoc]
  have e0 : ∀ w, plusSheet a b x w = (sgA w : ℂ) * A (atA 0 w) + (sgB w : ℂ) * B (atB 0 w) := fun w => by have := e1 0 w; rwa [add_zero] at this
  have split : ∑ w ∈ ways, (spoke v w : ℂ) * ((sgA w : ℂ) * A (atA 0 w) + (sgB w : ℂ) * B (atB 0 w)) + ∑ p ∈ corners, (rim v p : ℂ) * ((sgA (p.2 - p.1) : ℂ) * A (atA p.1 (p.2 - p.1)) + (sgB (p.2 - p.1) : ℂ) * B (atB p.1 (p.2 - p.1)))
      = (∑ w ∈ ways, (spoke v w : ℂ) * ((sgA w : ℂ) * A (atA 0 w)) + ∑ p ∈ corners, (rim v p : ℂ) * ((sgA (p.2 - p.1) : ℂ) * A (atA p.1 (p.2 - p.1)))) + (∑ w ∈ ways, (spoke v w : ℂ) * ((sgB w : ℂ) * B (atB 0 w)) + ∑ p ∈ corners, (rim v p : ℂ) * ((sgB (p.2 - p.1) : ℂ) * B (atB p.1 (p.2 - p.1)))) := by
    simp only [mul_add, Finset.sum_add_distrib]; ring
  rw [curvC]; simp only [e0, e1]
  rw [split, curv_by_place sgA atA A v near_A.1 near_A.2.1, curv_by_place sgB atB B v near_B.1 near_B.2.1, few _ A (starA v) (plus_table_a v hv) (near_A.2.2 v hv), few _ B (starB v) (plus_table_b v hv) (near_B.2.2 v hv)]
  simp only [starA, starB, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, A, B, plusSheet]
  push_cast
  simp only [add_zero, ← sub_eq_add_neg, ← add_assoc]
  ring

/-- The curvature of a sum. -/
theorem curvC_add (ψ φ : V4 → V4 → ℂ) (x v : V4) : curvC (fun x v => ψ x v + φ x v) x v = curvC ψ x v + curvC φ x v := by
  simp only [curvC, mul_add, Finset.sum_add_distrib]; ring

end RH.PairWaves

end

#print axioms RH.PairWaves.cross_curv
#print axioms RH.PairWaves.plus_curv
