import Vendor.Whole.Dec25.EichlerLink.Check
import Vendor.Whole.Nov11.HurwitzWilson.HurwitzWilson
import Vendor.Whole.Nov17.YmGapNewer.HalfBlock

/-!
# One inner product of quaternions: ym_gap's plaquette angle, the Hurwitz Wilson action, and Eichler's sums

`u₁v₁ + u₂v₂ + u₃v₃ + u₄v₄` on `ℤ⁴` is defined twice, and no file named both:
* `YangMills.PlaquetteAngle.dot` (`.lake/ym_gap/YMGap/PlaquetteAngle.lean:309`), with `lagrange` (the six projected areas of a
  plaquette) and `dot_mul` (a half-step scales it by the norm). That file is not in the build; `dot`, `coord`, `wedge` and `plane`
  are restated verbatim in `RH.TwinObjects.Angle`. Its `Q4`, `normSq`, `mul` are in the build (`YmGapNewer/HalfBlock.lean`) and
  are used by name.
* `RH.HurwitzWilson.dotZ` (`Vendor/Whole/Nov11/HurwitzWilson/HurwitzWilson.lean:43`), which picks the triangular plaquettes.

**The same object**: `dot_eq_dotZ`, `normSq_eq_sq4`, `normSq_eq_dotZ`; the 24 links `RH.HurwitzWilson.units` are the Hurwitz units
of `RH.DLadder.Four` in doubled coordinates (`units_eq_image`).

**Carried across.**
* to the Hurwitz action: `triangle_area` (each triangular plaquette spans squared area `12` in the units where a link has squared
  length `4`), `triangle_half_step` (a half-step by `x` of norm `k` turns it into one with links of squared length `4k` and squared
  area `12 k²`), `card_half_steps` (`24(p + 1)` half-steps at an odd prime `p`).
* to ym_gap: its `dot_mul` on the whole Hurwitz order, `dotZ_mul_left`.

**New, from both.** `dotZ_eq_trace`: the inner product of the links `y`, `z` is twice the trace of `ȳ z`, so the plaquette angle
is the angle of a conjugacy class. Hence, for one fixed link `y` (a unit) and `z` over the Hurwitz quaternions of norm `k`:
* `area_eq_disc`: the squared area of `y, z` is `4(4k − t²)`, `t = tr(ȳ z)`: minus four times the discriminant of `X² − tX + k`.
* **`heckeTr_eq_angles`**: Eichler's trace `heckeTr n k` is the sum over `z` of the spin-`n/2` character of the plaquette angle.
* **`area_mean`**, **`area_second`**: the squared area has mean `12k` and mean square `160k²`, the Haar values of `SU(2)`, for
  every `k`.
* **`area_third`**: its third moment is Haar's, `2240 k³` per link, minus `64 · heckeTr 6 k`: the first departure of the plaquette
  areas from Haar is the Hecke eigenform of weight 8 on `Γ₀(2)` (`area_third_eigenform`: there is one normalized eigenform `g` with
  third moment `2240 k³ |S k| − 1536 a_k(g)` for every `k ≥ 1`).

Not trivial: the identities `dot = dotZ` are renamings; the moments rest on `heckeTr_eq_zero` (no form of weight 4 or 6 on `Γ₀(2)`)
and the third on `eichler_link_one`.
-/

set_option autoImplicit false

noncomputable section

attribute [-instance] Classical.decEq
attribute [local instance 10000] instDecidableEqFin

namespace RH.TwinObjects

open YangMills.HalfBlock (Q4 normSq mul)
open RH.HurwitzWilson (dotZ Z4)
open RH.DLadder.Four RH.EichlerHurwitz Finset

/-! ## ym_gap's definitions, verbatim -/

namespace Angle

/-- `YangMills.PlaquetteAngle.dot` (`.lake/ym_gap/YMGap/PlaquetteAngle.lean:309`). -/
def dot (u v : Q4) : ℤ := u.1 * v.1 + u.2.1 * v.2.1 + u.2.2.1 * v.2.2.1 + u.2.2.2 * v.2.2.2

/-- `YangMills.CoarseLoopPairs.coord` (`.lake/ym_gap/YMGap/CoarseLoopPairs.lean:180`). -/
def coord (x : Q4) : Fin 4 → ℤ
  | 0 => x.1 | 1 => x.2.1 | 2 => x.2.2.1 | 3 => x.2.2.2

/-- `YangMills.SpatialClosedSet.plane` (`.lake/ym_gap/YMGap/SpatialClosedSet.lean:447`). -/
def plane : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (1, 2) | 4 => (1, 3) | 5 => (2, 3)

/-- `YangMills.CoarseLoopPairs.wedge` (`CoarseLoopPairs.lean:184`). -/
def wedge (u v : Q4) (c : Fin 6) : ℤ :=
  coord u (plane c).1 * coord v (plane c).2 - coord u (plane c).2 * coord v (plane c).1

end Angle

open Angle

/-- The squared area of the parallelogram of `u` and `v`: ym_gap's six projected areas, squared and added. -/
def areaSq (u v : Q4) : ℤ := ∑ c : Fin 6, wedge u v c ^ 2

/-! ## The same object -/

/-- **ym_gap's inner product is the Hurwitz action's.** -/
theorem dot_eq_dotZ : dot = dotZ := rfl

theorem normSq_eq_sq4 : normSq = sq4 := rfl

theorem normSq_eq_dotZ (u : Z4) : normSq u = dotZ u u := by
  simp only [normSq, dotZ]; ring

/-- `PlaquetteAngle.lagrange`, with `dotZ`. -/
theorem lagrange (u v : Z4) : areaSq u v = dotZ u u * dotZ v v - dotZ u v ^ 2 := by
  obtain ⟨u0, u1, u2, u3⟩ := u
  obtain ⟨v0, v1, v2, v3⟩ := v
  simp only [areaSq, Fin.sum_univ_six, wedge, coord, plane, dotZ]
  ring

/-- `PlaquetteAngle.dot_mul`, with `dotZ`. -/
theorem dotZ_mul (a u v : Z4) : dotZ (mul a u) (mul a v) = dotZ a a * dotZ u v := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨u0, u1, u2, u3⟩ := u
  obtain ⟨v0, v1, v2, v3⟩ := v
  simp only [dotZ, mul]
  ring

/-! ## The Hurwitz order in doubled coordinates -/

theorem dotZ_dbl_self (x : ℌ) : dotZ (dbl x) (dbl x) = 4 * (nrm x : ℤ) := by
  rw [← normSq_eq_dotZ, normSq_eq_sq4, sq4_dbl]

theorem units_iff (v : V4) : v ∈ RH.HurwitzWilson.units ↔ sq4 v = 4 := by
  have h : ∀ v ∈ T4, v ∈ RH.HurwitzWilson.units := by decide +kernel
  constructor
  · intro hv
    rw [← normSq_eq_sq4, normSq_eq_dotZ]; exact RH.HurwitzWilson.units_norm v hv
  · intro hv
    obtain ⟨a, b, c, d⟩ := v
    exact h _ ((mem_T4 a b c d).2 hv)

/-- **The 24 links of the Hurwitz Wilson action are the units of the Hurwitz order.** -/
theorem units_iff_unit (v : V4) : v ∈ RH.HurwitzWilson.units ↔ ∃ y ∈ S 1, dbl y = v := by
  rw [units_iff]
  constructor
  · intro h
    obtain ⟨x, hx, hv⟩ := exists_dbl (v := v) (k := 1) (by rw [h]; norm_num)
    exact ⟨x, mem_S.2 hx, hv⟩
  · rintro ⟨y, hy, rfl⟩
    rw [sq4_dbl, mem_S.1 hy]; norm_num

/-- **A half-step by a Hurwitz quaternion scales every inner product by its norm.** -/
theorem dotZ_mul_left (x y z : ℌ) : dotZ (dbl (x * y)) (dbl (x * z)) = (nrm x : ℤ) * dotZ (dbl y) (dbl z) := by
  rw [nrm_crd x]
  simp only [dbl, crd_mul]
  generalize crd x = a
  generalize crd y = b
  generalize crd z = c
  simp only [cm, dotZ, hnorm]
  ring

theorem dbl_one : dbl (1 : ℌ) = (2, 0, 0, 0) := by
  simp [dbl, one_eq_ofC, crd_ofC]

theorem dotZ_one (x : ℌ) : dotZ (dbl 1) (dbl x) = 2 * htr x := by
  rw [dbl_one]; simp [dotZ, dbl, htr]

/-- **The inner product of two Hurwitz links is twice the trace of the class between them.** -/
theorem dotZ_eq_trace {y : ℌ} (hy : y ∈ S 1) (z : ℌ) : dotZ (dbl y) (dbl z) = 2 * htr (hstar y * z) := by
  have h1 : nrm (hstar y) = 1 := by rw [nrm_hstar, mem_S.1 hy]
  have h := dotZ_mul_left (hstar y) y z
  rw [unit_left (mem_S.1 hy), dotZ_one, h1] at h
  rw [h]; norm_num

/-! ## The triangles of the Hurwitz action -/

/-- **Each triangular plaquette has squared area `12`**, links of squared length `4`. -/
theorem triangle_area {u w : Z4} (hu : u ∈ RH.HurwitzWilson.units) (hw : w ∈ RH.HurwitzWilson.units)
    (h : w - u ∈ RH.HurwitzWilson.units) : areaSq u w = 12 := by
  rw [lagrange, RH.HurwitzWilson.units_norm u hu, RH.HurwitzWilson.units_norm w hw,
    (RH.HurwitzWilson.tri_iff u hu w hw).1 h]
  norm_num

/-- **A half-step carries triangles to triangles**: links of squared length `4k`, inner product `2k`, squared area `12k²`. -/
theorem triangle_half_step {k : ℕ} {x y z : ℌ} (hx : x ∈ S k) (hy : y ∈ S 1) (hz : z ∈ S 1)
    (h : dbl z - dbl y ∈ RH.HurwitzWilson.units) :
    dotZ (dbl (x * y)) (dbl (x * y)) = 4 * k ∧ dotZ (dbl (x * z)) (dbl (x * z)) = 4 * k ∧
      dotZ (dbl (x * y)) (dbl (x * z)) = 2 * k ∧ areaSq (dbl (x * y)) (dbl (x * z)) = 12 * (k : ℤ) ^ 2 := by
  have e1 : dotZ (dbl (x * y)) (dbl (x * y)) = 4 * k := by
    rw [dotZ_dbl_self, nrm_mul, mem_S.1 hx, mem_S.1 hy, mul_one]
  have e2 : dotZ (dbl (x * z)) (dbl (x * z)) = 4 * k := by
    rw [dotZ_dbl_self, nrm_mul, mem_S.1 hx, mem_S.1 hz, mul_one]
  have e3 : dotZ (dbl (x * y)) (dbl (x * z)) = 2 * k := by
    rw [dotZ_mul_left, mem_S.1 hx, (RH.HurwitzWilson.tri_iff _ ((units_iff_unit _).2 ⟨y, hy, rfl⟩) _
      ((units_iff_unit _).2 ⟨z, hz, rfl⟩)).1 h, mul_comm]
  refine ⟨e1, e2, e3, ?_⟩
  rw [lagrange, e1, e2, e3]; ring

/-- The number of half-steps at an odd prime. -/
theorem card_half_steps {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (S p).card = 24 * (p + 1) := card_S_prime' hp hp2

/-! ## The plaquette angle of a link against the quaternions of norm `k` -/

/-- **The squared area is minus four times the discriminant of `X² − tX + k`.** -/
theorem area_eq_disc {k : ℕ} {y z : ℌ} (hy : y ∈ S 1) (hz : z ∈ S k) :
    areaSq (dbl y) (dbl z) = 4 * (4 * (k : ℤ) - htr (hstar y * z) ^ 2) := by
  rw [lagrange, dotZ_dbl_self, dotZ_dbl_self, dotZ_eq_trace hy, mem_S.1 hy, mem_S.1 hz]
  push_cast; ring

/-- A sum over the angles of one link does not depend on the link. -/
theorem sum_angles {M : Type*} [AddCommMonoid M] {y : ℌ} (hy : y ∈ S 1) (k : ℕ) (f : ℤ → M) :
    ∑ z ∈ S k, f (htr (hstar y * z)) = ∑ x ∈ S k, f (htr x) :=
  sum_S_unit_mul (u := hstar y) (mem_S.2 (by rw [nrm_hstar, mem_S.1 hy])) k fun x => f (htr x)

/-- **Eichler's trace is the sum of the characters of the plaquette angles**: for every unit link `y`,
`heckeTr n k = Σ_{N z = k} χ_n(⟨y, z⟩/2)`, `⟨ , ⟩` ym_gap's inner product. -/
theorem heckeTr_eq_angles {y : ℌ} (hy : y ∈ S 1) (n k : ℕ) :
    heckeTr n k = ∑ z ∈ S k, RH.LefschetzTau.symTrace n (dot (dbl y) (dbl z) / 2) k := by
  rw [heckeTr, ← sum_angles hy k fun t => RH.LefschetzTau.symTrace n t k]
  refine sum_congr rfl fun z _ => ?_
  rw [dot_eq_dotZ, dotZ_eq_trace hy, Int.mul_ediv_cancel_left _ (by norm_num)]

theorem sum_sq (k : ℕ) : ∑ x ∈ S k, htr x ^ 2 = k * (S k).card := by
  have h : heckeTr 2 k = 0 := heckeTr_eq_zero (Or.inr (Or.inl rfl)) k
  have e : ∀ x : ℌ, RH.LefschetzTau.symTrace 2 (htr x) k = htr x ^ 2 - k := fun x => by
    simp only [RH.LefschetzTau.symTrace]; ring
  rw [heckeTr] at h
  simp only [e, sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  linarith

theorem sum_four (k : ℕ) : ∑ x ∈ S k, htr x ^ 4 = 2 * k ^ 2 * (S k).card := by
  have h : heckeTr 4 k = 0 := heckeTr_eq_zero (Or.inr (Or.inr (Or.inl rfl))) k
  have e : ∀ x : ℌ, RH.LefschetzTau.symTrace 4 (htr x) k = htr x ^ 4 - 3 * k * htr x ^ 2 + k ^ 2 := fun x => by
    simp only [RH.LefschetzTau.symTrace]; ring
  rw [heckeTr] at h
  simp only [e, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_sq] at h
  linear_combination h

theorem sum_six (k : ℕ) : ∑ x ∈ S k, htr x ^ 6 = 5 * k ^ 3 * (S k).card + heckeTr 6 k := by
  have e : ∀ x : ℌ, RH.LefschetzTau.symTrace 6 (htr x) k =
      htr x ^ 6 - 5 * k * htr x ^ 4 + 6 * k ^ 2 * htr x ^ 2 - k ^ 3 := fun x => by
    simp only [RH.LefschetzTau.symTrace]; ring
  rw [heckeTr]
  simp only [e, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_sq, sum_four]
  ring

theorem sum_area {y : ℌ} (hy : y ∈ S 1) (k j : ℕ) :
    ∑ z ∈ S k, areaSq (dbl y) (dbl z) ^ j = ∑ x ∈ S k, (4 * (4 * (k : ℤ) - htr x ^ 2)) ^ j := by
  rw [← sum_angles hy k fun t => (4 * (4 * (k : ℤ) - t ^ 2)) ^ j]
  exact sum_congr rfl fun z hz => by rw [area_eq_disc hy hz]

/-- **The mean squared area of a link against the quaternions of norm `k` is `12k`**, three quarters of the largest value `16k`. -/
theorem area_mean {y : ℌ} (hy : y ∈ S 1) (k : ℕ) :
    ∑ z ∈ S k, areaSq (dbl y) (dbl z) = 12 * k * (S k).card := by
  have h := sum_area hy k 1
  simp only [pow_one, ← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, sum_sq] at h
  rw [h]; ring

/-- **The mean square of the squared area is `160k²`.** -/
theorem area_second {y : ℌ} (hy : y ∈ S 1) (k : ℕ) :
    ∑ z ∈ S k, areaSq (dbl y) (dbl z) ^ 2 = 160 * k ^ 2 * (S k).card := by
  have e : ∀ x : ℌ, (4 * (4 * (k : ℤ) - htr x ^ 2)) ^ 2 = 256 * k ^ 2 - 128 * k * htr x ^ 2 + 16 * htr x ^ 4 :=
    fun x => by ring
  rw [sum_area hy k 2]
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_sq, sum_four]
  ring

/-- **The third moment of the squared area is Haar's minus `64` times Eichler's trace at weight 8.** -/
theorem area_third {y : ℌ} (hy : y ∈ S 1) (k : ℕ) :
    ∑ z ∈ S k, areaSq (dbl y) (dbl z) ^ 3 = 2240 * k ^ 3 * (S k).card - 64 * heckeTr 6 k := by
  have e : ∀ x : ℌ, (4 * (4 * (k : ℤ) - htr x ^ 2)) ^ 3 =
      4096 * k ^ 3 - 3072 * k ^ 2 * htr x ^ 2 + 768 * k * htr x ^ 4 - 64 * htr x ^ 6 := fun x => by ring
  rw [sum_area hy k 3]
  simp only [e, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_sq, sum_four, sum_six]
  ring

open CongruenceSubgroup UpperHalfPlane in
/-- **The plaquette areas know a Hecke eigenform**: there is a normalized eigenform `g` of weight 8 on `Γ₀(2)` such that, for every
unit link and every `k ≥ 1`, the third moment of the squared areas is `2240 k³ |S k| − 1536 a_k(g)`. -/
theorem area_third_eigenform :
    ∃ g : CuspForm (Gamma0 2) (((6 : ℕ) : ℤ) + 2), RH.EichlerLink.IsNormalizedEigenformWt (((6 : ℕ) : ℤ) + 2) 2 g ∧
      ∀ y ∈ S 1, ∀ k : ℕ, 1 ≤ k →
        ((∑ z ∈ S k, areaSq (dbl y) (dbl z) ^ 3 : ℤ) : ℂ) =
          2240 * k ^ 3 * (S k).card - 1536 * (qExpansion 1 g).coeff k := by
  obtain ⟨g, hg, hc⟩ := RH.EichlerLink.eichler_link_one (n := 6) (by norm_num) invDim_checks.1
  refine ⟨g, hg, fun y hy k _ => ?_⟩
  rw [area_third hy k]
  push_cast
  linear_combination -64 * hc k

/-- The instance `k = 3`: `96` quaternions, third moment `5 787 648`, against Haar's `5 806 080`. -/
theorem area_third_three {y : ℌ} (hy : y ∈ S 1) : ∑ z ∈ S 3, areaSq (dbl y) (dbl z) ^ 3 = 5787648 := by
  rw [area_third hy, RH.EichlerLink.heckeTr_six_three, card_half_steps (by norm_num) (by norm_num)]
  norm_num

end RH.TwinObjects

#print axioms RH.TwinObjects.dot_eq_dotZ
#print axioms RH.TwinObjects.units_iff_unit
#print axioms RH.TwinObjects.dotZ_mul_left
#print axioms RH.TwinObjects.triangle_half_step
#print axioms RH.TwinObjects.heckeTr_eq_angles
#print axioms RH.TwinObjects.area_mean
#print axioms RH.TwinObjects.area_second
#print axioms RH.TwinObjects.area_third
#print axioms RH.TwinObjects.area_third_eigenform
#print axioms RH.TwinObjects.area_third_three
