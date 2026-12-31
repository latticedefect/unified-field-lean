import Vendor.Whole.Dec30.ThesisDirac.Protected
import Vendor.Whole.Dec27.ColourTime.ColourTime
import Vendor.Whole.Dec30.ThesisCh8.F4

/-!
# What is not a metric on the 24 ways: two numbers, one for each of three crosses less their mean, pulled back by 12

Tom, 2026-12-30: "please eserach rigoursly for things to join onto , everywhr and broadly".

Twelve lengths round a site, the same at every site, are the ten numbers of a metric, which nothing pulls back, and two more, which the curvature pulls back twelve times.

**Used by name.** `RH.ThesisCh8.short_triplet`, `d4_eq`, `f4_triality` (Hurwitz's 24 units are three cosets of `Q₈`, and `1 + i` turns them into the ways); `RH.LisiTriality.tri`; `RH.ColourTime.frame`; `even_is_move`, `wayCurv_blind` (a metric that is the same everywhere is a move of the sites).

* **`cross_iff`**, `cross_counts`: two ways belong to one cross if they are at right angles or on one line. That makes three crosses of 8. **`triangle_crosses`**: the three ways of a triangle are in three different ones.
* **`split`**: every field on the ways that is the same at all sites, and the same for a way and its reverse, is a metric and a twelfth of its own curvature. **`free_iff_metric`**: it has no curvature exactly if it is a metric. **`left_over_two`**, **`left_over_twelve`**, **`left_over_any`**: what is left over is one number for each cross, the three add up to nothing, every such triple occurs, and the curvature multiplies it by 12.
* **`two_threes`**: `F₄` has two threes. Turning the axes of space round moves the three crosses and keeps the classes `8_v`, `8_s`, `8_c`; Lisi's triality moves the classes and keeps every cross; Hurwitz's `ω` moves both. `frame_is_cross`: time and the three colours of `RH.ColourTime` are one cross.

**What it teaches.** Goldstone's count is exact on the ways: of the twelve numbers ten are free, the ten that `turns_stay` counts as broken, and no other is. Each cross pairs time with one axis of space, `t x | y z`, `t y | z x`, `t z | x y`. The two numbers left over say that the three ways to pair the four axes are not alike, and that a metric cannot say: for a metric each cross has the same mean, `½ tr h`. It costs 12 for a field that is the same at all sites. For long waves it is `12 − k²`, falling to 4 at the edge of the zone and never to 0 (computed), while a metric costs nothing, or `½ k²`, and in one shape `−½ k²`. Chapter 8's colour is the other three, `8_v`, `8_s`, `8_c`; the element it takes for the turn, `ω`, turns the crosses as well, Lisi's triality only the classes.

**Triviality check.** Tables over the 24 ways, decided by the kernel; `split` is one identity between `(v·w)²` and the crosses. The value 12 is `4 (3 − J)` on three points.
**A reading, not proved:** that the two are to be left out of physics because they are heavy. Their mass is of the size of the lattice. R. Kulkarni's preprints on Regge's calculus on this lattice (2026, not reviewed) have them as "non-metric bond modes" with a value above zero at `k = 0`; what could be read of them has no form and no value.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix RH.ThesisDirac
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## Three crosses of eight -/

/-- The cross of a way: which of the three ways to pair the four axes, `01|23`, `02|13`, `03|12`, has the two axes of the way in one pair. -/
def cross (v : Fin 4 → ℤ) : Fin 3 := if (v 0 = 0 ↔ v 1 = 0) then 0 else if (v 0 = 0 ↔ v 2 = 0) then 1 else 2

/-- Each cross has 8 ways: four axes at right angles, both ways along each. -/
theorem cross_counts : ∀ c, (ways.filter fun v => cross v = c).card = 8 := by decide +kernel

/-- Two ways are in one cross exactly if they are at right angles or on one line. So the crosses are not a choice. -/
theorem cross_iff : ∀ v ∈ ways, ∀ w ∈ ways, cross v = cross w ↔ gram v w = 0 ∨ w = v ∨ w = -v := by decide +kernel

/-- The three ways of a triangle are in three different crosses. -/
theorem triangle_crosses : ∀ v ∈ ways, ∀ w ∈ ways, gram v w = 1 → cross v ≠ cross w ∧ cross v ≠ cross (v - w) ∧ cross w ≠ cross (v - w) := by decide +kernel

/-! ## An even field is a metric and what its curvature sees -/

/-- The metric that a field on the ways makes. -/
def metricOf (φ : (Fin 4 → ℤ) → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => ∑ w ∈ ways, φ w * ((w μ : ℝ) * w ν / 8 - if μ = ν then 1 / 24 else 0)

theorem metricOf_symm (φ : (Fin 4 → ℤ) → ℝ) (μ ν : Fin 4) : metricOf φ μ ν = metricOf φ ν μ := by
  show ∑ w ∈ ways, φ w * ((w μ : ℝ) * w ν / 8 - if μ = ν then 1 / 24 else 0) = ∑ w ∈ ways, φ w * ((w ν : ℝ) * w μ / 8 - if ν = μ then 1 / 24 else 0)
  refine Finset.sum_congr rfl fun w _ => ?_
  have : (if μ = ν then (1 / 24 : ℝ) else 0) = if ν = μ then 1 / 24 else 0 := by simp only [eq_comm]
  rw [this, mul_comm (w μ : ℝ)]

theorem ways_length : ∀ v ∈ ways, ∑ i, v i * v i = 2 := by decide +kernel

theorem quad_metricOf (φ : (Fin 4 → ℤ) → ℝ) {v : Fin 4 → ℤ} (hv : v ∈ ways) : quad (metricOf φ) v = ∑ w ∈ ways, φ w * ((gram v w : ℝ) ^ 2 / 8 - 1 / 12) := by
  have l : ∑ i, (v i : ℝ) * v i = 2 := by exact_mod_cast ways_length v hv
  have g : ∀ w : Fin 4 → ℤ, ∑ μ, ∑ ν, ((w μ : ℝ) * w ν / 8 - if μ = ν then 1 / 24 else 0) * ((v μ : ℝ) * v ν) = (gram v w : ℝ) ^ 2 / 8 - 1 / 12 := fun w => by
    have a : ∑ μ, ∑ ν, ((w μ : ℝ) * w ν / 8 - if μ = ν then 1 / 24 else 0) * ((v μ : ℝ) * v ν) = (∑ μ, (v μ : ℝ) * w μ) ^ 2 / 8 - (∑ i, (v i : ℝ) * v i) / 24 := by
      simp only [Fin.sum_univ_four]; simp; ring
    rw [a, l, ThesisDirac.gram]; push_cast; ring
  simp only [quad, metricOf, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun μ _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← g w, Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ => by ring

theorem corners_way : ∀ p ∈ corners, p.2 - p.1 ∈ ways := fun _ hp => (Finset.mem_filter.1 hp).2

theorem rule_even : ∀ v ∈ ways, ∀ w ∈ ways, (spoke v w + ∑ p ∈ corners with p.2 - p.1 = w, rim v p) + (spoke v (-w) + ∑ p ∈ corners with p.2 - p.1 = -w, rim v p) = if cross w = cross v then 8 else -4 := by decide +kernel

/-- **The curvature of an even field**: the ways of its own cross count whole, and take away half of the others. -/
theorem even_curv {φ : (Fin 4 → ℤ) → ℝ} (hφ : ∀ w ∈ ways, φ (-w) = φ w) (x : Fin 4 → ℤ) {v : Fin 4 → ℤ} (hv : v ∈ ways) :
    wayCurv (fun _ => φ) x v = ∑ w ∈ ways, (if cross w = cross v then 1 else -(1 / 2)) * φ w := by
  have a : ∑ p ∈ corners, (rim v p : ℝ) * φ (p.2 - p.1) = ∑ w ∈ ways, ((∑ p ∈ corners with p.2 - p.1 = w, rim v p : ℤ) : ℝ) * φ w := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => p.2 - p.1) corners_way]
    refine Finset.sum_congr rfl fun w _ => ?_
    push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
  have b : wayCurv (fun _ => φ) x v = (∑ w ∈ ways, ((spoke v w + ∑ p ∈ corners with p.2 - p.1 = w, rim v p : ℤ) : ℝ) * φ w) / 4 := by
    rw [wayCurv, a, ← Finset.sum_add_distrib]; congr 1; exact Finset.sum_congr rfl fun w _ => by push_cast; ring
  have c : ∑ w ∈ ways, ((spoke v w + ∑ p ∈ corners with p.2 - p.1 = w, rim v p : ℤ) : ℝ) * φ w = ∑ w ∈ ways, ((spoke v (-w) + ∑ p ∈ corners with p.2 - p.1 = -w, rim v p : ℤ) : ℝ) * φ w :=
    Finset.sum_nbij' (fun w => -w) (fun w => -w) ways_neg ways_neg (fun w _ => neg_neg w) (fun w _ => neg_neg w) fun w hw => by rw [neg_neg, hφ w hw]
  have d : 2 * ∑ w ∈ ways, ((spoke v w + ∑ p ∈ corners with p.2 - p.1 = w, rim v p : ℤ) : ℝ) * φ w = ∑ w ∈ ways, ((if cross w = cross v then 8 else -4 : ℤ) : ℝ) * φ w := by
    rw [two_mul]; nth_rw 2 [c]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w hw => by rw [← rule_even v hv w hw]; push_cast; ring
  have e : ∑ w ∈ ways, ((if cross w = cross v then 8 else -4 : ℤ) : ℝ) * φ w = 8 * ∑ w ∈ ways, (if cross w = cross v then 1 else -(1 / 2)) * φ w := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w _ => by split_ifs <;> push_cast <;> ring
  rw [b]; linarith

theorem split_rule : ∀ v ∈ ways, ∀ w ∈ ways, (12 * ((if w = v then 1 else 0) + (if w = -v then 1 else 0)) - 3 * gram v w ^ 2 + 2 : ℤ) = if cross w = cross v then 2 else -1 := by decide +kernel

/-- **Every even field on the ways is a metric, and a twelfth of its own curvature.** -/
theorem split {φ : (Fin 4 → ℤ) → ℝ} (hφ : ∀ w ∈ ways, φ (-w) = φ w) (x : Fin 4 → ℤ) {v : Fin 4 → ℤ} (hv : v ∈ ways) : φ v = quad (metricOf φ) v + wayCurv (fun _ => φ) x v / 12 := by
  have s : φ v = ∑ w ∈ ways, φ w * ((((if w = v then 1 else 0) + (if w = -v then 1 else 0) : ℤ) : ℝ) / 2) := by
    have : ∀ w ∈ ways, φ w * ((((if w = v then 1 else 0) + (if w = -v then 1 else 0) : ℤ) : ℝ) / 2) = (if w = v then φ w / 2 else 0) + (if w = -v then φ w / 2 else 0) := fun w _ => by push_cast; split_ifs <;> ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_ite_eq' ways v, Finset.sum_ite_eq' ways (-v), if_pos hv, if_pos (ways_neg v hv), hφ v hv]; ring
  rw [quad_metricOf φ hv, even_curv hφ x hv, s, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w hw => ?_
  have k : ((12 * ((if w = v then 1 else 0) + (if w = -v then 1 else 0)) - 3 * gram v w ^ 2 + 2 : ℤ) : ℝ) = ((if cross w = cross v then 2 else -1 : ℤ) : ℝ) := by rw [split_rule v hv w hw]
  have t : (if cross w = cross v then (1 : ℝ) else -(1 / 2)) = ((if cross w = cross v then 2 else -1 : ℤ) : ℝ) / 2 := by split_ifs <;> norm_num
  rw [t, ← k]; push_cast; ring

theorem wayCurv_congr {ψ χ : (Fin 4 → ℤ) → (Fin 4 → ℤ) → ℝ} (h : ∀ x, ∀ v ∈ ways, ψ x v = χ x v) (x v : Fin 4 → ℤ) : wayCurv ψ x v = wayCurv χ x v := by
  have a : ∑ w ∈ ways, (spoke v w : ℝ) * ψ x w = ∑ w ∈ ways, (spoke v w : ℝ) * χ x w := Finset.sum_congr rfl fun w hw => by rw [h x w hw]
  have b : ∑ p ∈ corners, (rim v p : ℝ) * ψ (x + p.1) (p.2 - p.1) = ∑ p ∈ corners, (rim v p : ℝ) * χ (x + p.1) (p.2 - p.1) := Finset.sum_congr rfl fun p hp => by rw [h _ _ (corners_way p hp)]
  rw [wayCurv, wayCurv, a, b]

/-- **The metrics are exactly what is free.** An even field that is the same at all sites has no curvature on any way exactly if it is a metric, `h(v, v)`. -/
theorem free_iff_metric {φ : (Fin 4 → ℤ) → ℝ} (hφ : ∀ w ∈ ways, φ (-w) = φ w) (x : Fin 4 → ℤ) :
    (∀ v ∈ ways, wayCurv (fun _ => φ) x v = 0) ↔ ∃ h : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, h μ ν = h ν μ) ∧ ∀ v ∈ ways, φ v = quad h v := by
  constructor
  · intro z; exact ⟨metricOf φ, metricOf_symm φ, fun v hv => by rw [split hφ x hv, z v hv]; ring⟩
  · rintro ⟨h, -, e⟩ v hv
    rw [wayCurv_congr (χ := moved fun x μ => ∑ ν, h μ ν * x ν) (fun y w hw => by rw [e w hw]; exact even_is_move h y w) x v]
    exact wayCurv_blind _ x hv

theorem curv_even {φ : (Fin 4 → ℤ) → ℝ} (hφ : ∀ w ∈ ways, φ (-w) = φ w) (x : Fin 4 → ℤ) : ∀ v ∈ ways, wayCurv (fun _ => φ) x (-v) = wayCurv (fun _ => φ) x v := fun v hv => by
  have c : ∀ v ∈ ways, cross (-v) = cross v := by decide +kernel
  rw [even_curv hφ x hv, even_curv hφ x (ways_neg v hv), c v hv]

/-- **What is left over is pulled back, by 12**: the curvature of an even field, taken again, is 12 times itself. -/
theorem left_over_twelve {φ : (Fin 4 → ℤ) → ℝ} (hφ : ∀ w ∈ ways, φ (-w) = φ w) (x : Fin 4 → ℤ) {v : Fin 4 → ℤ} (hv : v ∈ ways) :
    wayCurv (fun _ => wayCurv (fun _ => φ) x) x v = 12 * wayCurv (fun _ => φ) x v := by
  have m : wayCurv (fun _ => fun v => quad (metricOf φ) v) x v = 0 := (free_iff_metric (φ := fun v => quad (metricOf φ) v) (fun w _ => by simp only [quad, Pi.neg_apply, Int.cast_neg, neg_mul_neg]) x).2 ⟨metricOf φ, metricOf_symm φ, fun _ _ => rfl⟩ v hv
  have a : wayCurv (fun _ => φ) x v = wayCurv (fun (_ : Fin 4 → ℤ) v => quad (metricOf φ) v + (1 / 12) * wayCurv (fun _ => φ) x v) x v :=
    wayCurv_congr (fun _ w hw => by have := split hφ x hw; linarith) x v
  have b : wayCurv (fun (_ : Fin 4 → ℤ) v => (1 / 12 : ℝ) * wayCurv (fun _ => φ) x v) x v = 1 / 12 * wayCurv (fun _ => wayCurv (fun _ => φ) x) x v := by
    rw [wayCurv, wayCurv, mul_div_assoc', mul_add, Finset.mul_sum, Finset.mul_sum]; congr 2 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  rw [wayCurv_add, m, b, zero_add] at a; linarith

/-- And it is two numbers: one for each cross, and the three add up to nothing. -/
theorem left_over_two {φ : (Fin 4 → ℤ) → ℝ} (hφ : ∀ w ∈ ways, φ (-w) = φ w) (x : Fin 4 → ℤ) :
    (∀ v ∈ ways, ∀ w ∈ ways, cross v = cross w → wayCurv (fun _ => φ) x v = wayCurv (fun _ => φ) x w) ∧
      ∀ v ∈ ways, ∀ w ∈ ways, gram v w = 1 → wayCurv (fun _ => φ) x v + wayCurv (fun _ => φ) x w + wayCurv (fun _ => φ) x (v - w) = 0 := by
  constructor
  · intro v hv w hw h; rw [even_curv hφ x hv, even_curv hφ x hw, h]
  · intro v hv w hw h
    have s : v - w ∈ ways := (by decide +kernel : ∀ v ∈ ways, ∀ w ∈ ways, gram v w = 1 → v - w ∈ ways) v hv w hw h
    rw [even_curv hφ x hv, even_curv hφ x hw, even_curv hφ x s, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun u hu => ?_
    have z : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → (if d = a then (2 : ℤ) else -1) + (if d = b then 2 else -1) + (if d = c then 2 else -1) = 0 := by decide
    obtain ⟨t1, t2, t3⟩ := triangle_crosses v hv w hw h
    have := z _ _ _ (cross u) t1 t2 t3
    have r : ((if cross u = cross v then (2 : ℤ) else -1 : ℤ) : ℝ) + ((if cross u = cross w then (2 : ℤ) else -1 : ℤ) : ℝ) + ((if cross u = cross (v - w) then (2 : ℤ) else -1 : ℤ) : ℝ) = 0 := by exact_mod_cast this
    have e : ∀ c, (if cross u = c then (1 : ℝ) else -(1 / 2)) = ((if cross u = c then (2 : ℤ) else -1 : ℤ) : ℝ) / 2 := fun c => by split_ifs <;> norm_num
    rw [e, e, e]; linear_combination φ u / 2 * r

/-- **Every such pair of numbers occurs**: put a number on each cross, the three with the sum 0. That field is all left over: its curvature is 12 times itself. So the twelve numbers are ten of a metric and exactly two more. -/
theorem left_over_any {c : Fin 3 → ℝ} (hc : c 0 + c 1 + c 2 = 0) (x : Fin 4 → ℤ) {v : Fin 4 → ℤ} (hv : v ∈ ways) : wayCurv (fun _ => fun w => c (cross w)) x v = 12 * c (cross v) := by
  rw [even_curv (φ := fun w => c (cross w)) (fun w hw => by rw [(by decide +kernel : ∀ v ∈ ways, cross (-v) = cross v) w hw]) x hv]
  have f : ∑ w ∈ ways, (if cross w = cross v then (1 : ℝ) else -(1 / 2)) * c (cross w) = ∑ k : Fin 3, ∑ w ∈ ways.filter (fun w => cross w = k), (if k = cross v then (1 : ℝ) else -(1 / 2)) * c k := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := cross) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun w hw => by rw [(Finset.mem_filter.1 hw).2]
  rw [f]; simp only [Finset.sum_const, cross_counts, nsmul_eq_mul, Fin.sum_univ_three]
  generalize cross v = k; fin_cases k <;> simp <;> linarith

/-! ## The two threes of `F₄` -/

open RH.ThesisCh8 in
/-- **The three crosses are the three cosets of `Q₈` in Hurwitz's units, turned by `1 + i`** (in doubled coordinates): the long roots of `F₄` beside the short ones of `RH.ThesisCh8.short_triplet`. -/
theorem crosses_from_units : (ways.filter fun v => cross v = 0).image (fun v i => 2 * v i) = q8.image (dmul onePlusI) ∧ (ways.filter fun v => cross v = 1).image (fun v i => 2 * v i) = spinE.image (dmul onePlusI) ∧
    (ways.filter fun v => cross v = 2).image (fun v i => 2 * v i) = spinO.image (dmul onePlusI) := by decide +kernel

/-- Turning the three axes of space round, time as it is. -/
def spin3 (x : Fin 4 → ℤ) : Fin 4 → ℤ := ![x 0, x 3, x 1, x 2]

/-- Lisi's triality on the first four of the doubled coordinates of `E₈`. -/
def tri4 (x : Fin 4 → ℤ) : Fin 4 → ℤ := fun i => RH.LisiTriality.tri ![x 0, x 1, x 2, x 3, 0, 0, 0, 0] (Fin.castAdd 4 i)

open RH.ThesisCh8 in
/-- **Two threes, and what turns which.** Turning space round moves the three crosses round and keeps each of the classes `8_v`, `8_s`, `8_c`. Triality moves the three classes round and keeps every cross. Hurwitz's `ω` moves both, the crosses the other way round. -/
theorem two_threes :
    ((∀ v ∈ ways, spin3 v ∈ ways ∧ cross (spin3 v) = cross v + 1) ∧ q8.image spin3 = q8 ∧ spinE.image spin3 = spinE ∧ spinO.image spin3 = spinO) ∧
    ((∀ v ∈ ways, ∃ w ∈ ways, tri4 (fun i => 2 * v i) = (fun i => 2 * w i) ∧ cross w = cross v) ∧ q8.image tri4 = spinE ∧ spinE.image tri4 = spinO ∧ spinO.image tri4 = q8) ∧
    ((∀ v ∈ ways, ∃ w ∈ ways, dmul omg (fun i => 2 * v i) = (fun i => 2 * w i) ∧ cross w = cross v + 2) ∧ q8.image (dmul omg) = spinE ∧ spinE.image (dmul omg) = spinO ∧ spinO.image (dmul omg) = q8) := by
  refine ⟨?_, ?_, ?_, f4_triality.2.2.2⟩ <;> decide +kernel

/-- **Time and the three colours of `RH.ColourTime` are one cross**: they are at right angles. So those colours are not the crosses. -/
theorem frame_is_cross : ∀ i, ∃ w ∈ ways, (∀ k : Fin 4, RH.ColourTime.frame 0 i (Fin.castAdd 4 k) = 2 * w k) ∧ cross w = 2 := by decide +kernel

end RH.WaysJoins
