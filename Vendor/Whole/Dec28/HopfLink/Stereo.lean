import Vendor.Whole.Dec28.HopfLink.Linked
import Vendor.Whole.Dec28.HopfLink.Deform

/-!
# The circles in ordinary space

Tom, 2026-12-28: "Prove the Hopf circles are linked once".

* `st`: the three-sphere laid out in space from the point `(0, 0, 0, 1)`; `dst` its derivative. It stretches all lengths at a point by the same factor (`nsq_st_sub`, `nsq_dst`).
* **`G_le`**: so the element of Gauss's integral of two circles is at most `1/|X − Y|²`, with the distance measured on the sphere: it stays bounded when a circle runs through infinity.
* `pf M = M₀₁M₂₃ − M₀₂M₁₃ + M₀₃M₁₂` is `1` or `−1` (`pf_sq`): the hand of the fibration. **`pf_identity`**.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Matrix Set MeasureTheory Filter Topology

/-- The sphere laid out in space. -/
def st (v : Fin 4 → ℝ) : V3 := ![v 0 / (1 - v 3), v 1 / (1 - v 3), v 2 / (1 - v 3)]

/-- Its derivative at `v` in the direction `a`. -/
def dst (v a : Fin 4 → ℝ) : V3 := ![a 0 / (1 - v 3) + v 0 * a 3 / (1 - v 3) ^ 2, a 1 / (1 - v 3) + v 1 * a 3 / (1 - v 3) ^ 2, a 2 / (1 - v 3) + v 2 * a 3 / (1 - v 3) ^ 2]

/-- The point that goes to infinity. -/
def pole : Fin 4 → ℝ := ![0, 0, 0, 1]

theorem unit_iff (v : Fin 4 → ℝ) : v ⬝ᵥ v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by simp only [dotProduct, Fin.sum_univ_four]; ring

theorem pole_unit : pole ⬝ᵥ pole = 1 := by simp [pole]

theorem eq_pole {v : Fin 4 → ℝ} (hv : v ⬝ᵥ v = 1) (h : v 3 = 1) : v = pole := by
  rw [unit_iff, h] at hv
  have a : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have b : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have c : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  funext i; fin_cases i <;> simp [pole, a, b, c, h]

theorem lt_one {v : Fin 4 → ℝ} (hv : v ⬝ᵥ v = 1) (h : v 3 ≠ 1) : 0 < 1 - v 3 := by
  rw [unit_iff] at hv
  have : v 3 ≤ 1 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  rcases this.lt_or_eq with h1 | h1
  · linarith
  · exact absurd h1 h

/-- The square of the distance on the sphere. -/
def d4 (v w : Fin 4 → ℝ) : ℝ := (v 0 - w 0) ^ 2 + (v 1 - w 1) ^ 2 + (v 2 - w 2) ^ 2 + (v 3 - w 3) ^ 2

theorem d4_pos {v w : Fin 4 → ℝ} (h : v ≠ w) : 0 < d4 v w := by
  refine lt_of_le_of_ne (by unfold d4; positivity) fun h0 => h ?_
  unfold d4 at h0
  have s0 := sq_nonneg (v 0 - w 0); have s1 := sq_nonneg (v 1 - w 1); have s2 := sq_nonneg (v 2 - w 2); have s3 := sq_nonneg (v 3 - w 3)
  have k0 : v 0 = w 0 := sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (by linarith))
  have k1 : v 1 = w 1 := sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (by linarith))
  have k2 : v 2 = w 2 := sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (by linarith))
  have k3 : v 3 = w 3 := sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 (by linarith))
  funext i; fin_cases i <;> assumption

theorem nsq_st_sub {v w : Fin 4 → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (h1 : v 3 ≠ 1) (h2 : w 3 ≠ 1) : nsq (st v - st w) = d4 v w / ((1 - v 3) * (1 - w 3)) := by
  have a := (lt_one hv h1).ne'
  have b := (lt_one hw h2).ne'
  rw [unit_iff] at hv hw
  simp only [nsq, st, d4, Pi.sub_apply, cons_val_zero, cons_val_one, cons_val]
  field_simp
  linear_combination ((1 - w 3) ^ 2 - (1 - v 3) * (1 - w 3)) * hv + ((1 - v 3) ^ 2 - (1 - v 3) * (1 - w 3)) * hw

theorem nsq_dst {v a : Fin 4 → ℝ} (hv : v ⬝ᵥ v = 1) (h1 : v 3 ≠ 1) (ha : a ⬝ᵥ a = 1) (hva : v ⬝ᵥ a = 0) : nsq (dst v a) = 1 / (1 - v 3) ^ 2 := by
  have h := (lt_one hv h1).ne'
  rw [unit_iff] at hv ha
  simp only [dotProduct, Fin.sum_univ_four] at hva
  simp only [nsq, dst, cons_val_zero, cons_val_one, cons_val]
  field_simp
  linear_combination (1 - v 3) ^ 2 * ha + a 3 ^ 2 * hv + 2 * a 3 * (1 - v 3) * hva

/-- The volume of a box is at most the product of its sides. -/
theorem det3_sq_le (r a b : V3) : det3 r a b ^ 2 ≤ nsq r * (nsq a * nsq b) := by
  set c0 := a 1 * b 2 - a 2 * b 1 with h0
  set c1 := a 2 * b 0 - a 0 * b 2 with h1
  set c2 := a 0 * b 1 - a 1 * b 0 with h2
  have e : det3 r a b = r 0 * c0 + r 1 * c1 + r 2 * c2 := by rw [h0, h1, h2, det3]; ring
  have k1 : (r 0 * c0 + r 1 * c1 + r 2 * c2) ^ 2 ≤ nsq r * (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) := by
    unfold nsq; nlinarith [sq_nonneg (r 0 * c1 - r 1 * c0), sq_nonneg (r 0 * c2 - r 2 * c0), sq_nonneg (r 1 * c2 - r 2 * c1)]
  have k2 : c0 ^ 2 + c1 ^ 2 + c2 ^ 2 ≤ nsq a * nsq b := by
    have : nsq a * nsq b - (c0 ^ 2 + c1 ^ 2 + c2 ^ 2) = (a 0 * b 0 + a 1 * b 1 + a 2 * b 2) ^ 2 := by rw [h0, h1, h2]; unfold nsq; ring
    nlinarith [sq_nonneg (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)]
  rw [e]
  exact k1.trans (mul_le_mul_of_nonneg_left k2 (nsq_nonneg r))

theorem dst_pole {v a : Fin 4 → ℝ} (h : v 3 = 1) : dst v a = 0 := by
  funext i; fin_cases i <;> simp [dst, h]

/-- **The element of Gauss's integral is bounded by the distance on the sphere.** -/
theorem G_le {v w a b : Fin 4 → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1) (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hva : v ⬝ᵥ a = 0) (hwb : w ⬝ᵥ b = 0) (h : v ≠ w) :
    |W (st v - st w) (dst v a) (dst w b)| ≤ 1 / d4 v w := by
  have hd := d4_pos h
  by_cases h1 : v 3 = 1
  · rw [dst_pole h1, W, show det3 (st v - st w) 0 (dst w b) = 0 by simp [det3], zero_div, abs_zero]; positivity
  by_cases h2 : w 3 = 1
  · rw [dst_pole h2, W, show det3 (st v - st w) (dst v a) 0 = 0 by simp [det3], zero_div, abs_zero]; positivity
  have p1 := lt_one hv h1
  have p2 := lt_one hw h2
  have e := nsq_st_sub hv hw h1 h2
  have hn : 0 < nsq (st v - st w) := by rw [e]; positivity
  have hs := Real.sqrt_pos.2 hn
  have hs2 := Real.sq_sqrt hn.le
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  have k := det3_sq_le (st v - st w) (dst v a) (dst w b)
  rw [nsq_dst hv h1 ha hva, nsq_dst hw h2 hb hwb] at k
  have e6 : (√(nsq (st v - st w)) ^ 3) ^ 2 = nsq (st v - st w) ^ 3 := by rw [← hs2]; ring_nf; rw [hs2]
  rw [W, div_pow, e6, div_le_iff₀ (by positivity)]
  refine k.trans (le_of_eq ?_)
  rw [e]; field_simp

/-! ## The hand -/

/-- The Pfaffian of `M`. -/
def pf (M : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := M 0 1 * M 2 3 - M 0 2 * M 1 3 + M 0 3 * M 1 2

variable {M : Matrix (Fin 4) (Fin 4) ℝ} (hM : IsHopf M)
include hM

theorem IsHopf.ent (i j : Fin 4) : M j i = -M i j := by
  have := congrFun (congrFun hM.anti i) j
  simpa using this

/-- The entries: `(M₂₃, M₃₁, M₁₂) = pf M · (M₀₁, M₀₂, M₀₃)`, a unit vector. -/
theorem IsHopf.entries : M 2 3 = pf M * M 0 1 ∧ M 1 3 = -(pf M * M 0 2) ∧ M 1 2 = pf M * M 0 3 ∧ M 0 1 ^ 2 + M 0 2 ^ 2 + M 0 3 ^ 2 = 1 ∧ pf M ^ 2 = 1 ∧ ∀ i, M i i = 0 := by
  have z : ∀ i, M i i = 0 := fun i => by linarith [hM.ent i i]
  have s : ∀ i j, ∑ k, M i k * M k j = -(1 : Matrix (Fin 4) (Fin 4) ℝ) i j := fun i j => by
    have := congrFun (congrFun hM.sq i) j
    rwa [Matrix.mul_apply] at this
  have a00 := s 0 0; have a11 := s 1 1; have a22 := s 2 2; have a33 := s 3 3
  have a01 := s 0 1; have a02 := s 0 2; have a03 := s 0 3; have a12 := s 1 2; have a13 := s 1 3; have a23 := s 2 3
  simp only [Fin.sum_univ_four, z, hM.ent 0 1, hM.ent 0 2, hM.ent 0 3, hM.ent 1 2, hM.ent 1 3, hM.ent 2 3, Matrix.one_apply, Fin.isValue, Fin.reduceEq, if_true, if_false] at a00 a11 a22 a33 a01 a02 a03 a12 a13 a23
  have e1 : M 2 3 = pf M * M 0 1 := by unfold pf; linear_combination M 2 3 * a11 - M 1 3 * a12 + M 1 2 * a13
  have e2 : M 1 3 = -(pf M * M 0 2) := by unfold pf; linear_combination M 1 3 * a22 - M 2 3 * a12 - M 1 2 * a23
  have e3 : M 1 2 = pf M * M 0 3 := by unfold pf; linear_combination M 1 2 * a33 + M 2 3 * a13 - M 1 3 * a23
  have e4 : M 0 1 ^ 2 + M 0 2 ^ 2 + M 0 3 ^ 2 = 1 := by linear_combination -a00
  refine ⟨e1, e2, e3, e4, ?_, z⟩
  have e5 : M 2 3 ^ 2 + M 1 3 ^ 2 + M 1 2 ^ 2 = 1 := by linear_combination (-(1 : ℝ) / 2) * (a11 + a22 + a33) - 1 / 2 * e4
  rw [e1, e2, e3] at e5
  linear_combination e5 - pf M ^ 2 * e4

theorem pf_sq : pf M ^ 2 = 1 := hM.entries.2.2.2.2.1

/-- **What Gauss's integral comes down to**: `Y · (m × MY) = pf M · (|Y|² − (m · Y)²)` in the three directions across the pole, `m` the direction of the circle through it. -/
theorem pf_identity (Y : Fin 4 → ℝ) : det3 ![Y 0, Y 1, Y 2] ![M 0 3, M 1 3, M 2 3] ![(M *ᵥ Y) 0, (M *ᵥ Y) 1, (M *ᵥ Y) 2] =
    pf M * (Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2 - (M 0 3 * Y 0 + M 1 3 * Y 1 + M 2 3 * Y 2) ^ 2) := by
  obtain ⟨e1, e2, e3, e4, e5, z⟩ := hM.entries
  have h10 := hM.ent 0 1; have h20 := hM.ent 0 2; have h21 := hM.ent 1 2
  simp only [det3, mulVec, dotProduct, Fin.sum_univ_four, cons_val_zero, cons_val_one, cons_val, z, h10, h20, h21]
  rw [e1, e2, e3]
  generalize pf M = σ at *
  generalize M 0 1 = a at *
  generalize M 0 2 = b at *
  generalize M 0 3 = c at *
  linear_combination σ * (Y 0 ^ 2 + Y 1 ^ 2 + Y 2 ^ 2) * e4 + (σ * (b * Y 1 - a * Y 2) ^ 2 - b * c * Y 0 * Y 1 + a * c * Y 0 * Y 2) * e5

end RH.HopfLink
