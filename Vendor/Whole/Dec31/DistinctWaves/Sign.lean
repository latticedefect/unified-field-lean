import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Two traces with the same square differ by a character

Tom, 2026-12-31: "Start the waves".

`t₁`, `t₂` are the traces of two representations of a group `G` in `SU(2)`. All that is used of them is the trace identity `t(xy) + t(xy⁻¹) = t(x) t(y)`. If `t₁² = t₂²` on `G`, then `t₁ = χ t₂` for a continuous character `χ : G → {±1}` (`exists_sign`).

Where `t₂ ≠ 0` the sign is `t₁/t₂`, and the trace identity makes it multiplicative as long as no trace that occurs is `0` (`ratio_mul`). Where `t₂ = 0` it is carried from a neighbour: `χ(z) = (t₁/t₂)(zw) (t₁/t₂)(w)`. That needs, for any finite set of `g`, one `u` with `t₁(gu) ≠ 0` for all of them (`Generic`). Without it the
statement is false: in the group of the quaternions `±1, ±i, ±j, ±k` nearly every trace is `0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DistinctWaves

open Filter Topology

variable {G : Type*} [Group G]

/-- The trace identity of `SL₂`. -/
def TraceId (t : G → ℂ) : Prop := ∀ x y, t (x * y) + t (x * y⁻¹) = t x * t y

/-- For any finite set of `g` there is one `u` with `t(gu) ≠ 0` for all of them. -/
def Generic (t : G → ℂ) : Prop := ∀ S : Finset G, ∃ u, ∀ g ∈ S, t (g * u) ≠ 0

variable {t₁ t₂ : G → ℂ}

omit [Group G] in
theorem ne_iff (hs : ∀ z, t₁ z ^ 2 = t₂ z ^ 2) (z : G) : t₁ z ≠ 0 ↔ t₂ z ≠ 0 := by
  rw [← pow_ne_zero_iff (n := 2) two_ne_zero, hs, pow_ne_zero_iff two_ne_zero]

omit [Group G] in
theorem ratio_sq (hs : ∀ z, t₁ z ^ 2 = t₂ z ^ 2) {z : G} (h : t₁ z ≠ 0) : (t₁ z / t₂ z) * (t₁ z / t₂ z) = 1 := by
  rw [← sq, div_pow, hs, div_self (pow_ne_zero 2 ((ne_iff hs z).1 h))]

/-- **The sign is multiplicative where no trace is `0`.** -/
theorem ratio_mul (h1 : TraceId t₁) (h2 : TraceId t₂) (hs : ∀ z, t₁ z ^ 2 = t₂ z ^ 2) {x y : G} (hx : t₁ x ≠ 0) (hy : t₁ y ≠ 0) (hxy : t₁ (x * y) ≠ 0) :
    t₁ (x * y) / t₂ (x * y) = t₁ x / t₂ x * (t₁ y / t₂ y) := by
  have hx' := (ne_iff hs x).1 hx
  have hy' := (ne_iff hs y).1 hy
  have hxy' := (ne_iff hs (x * y)).1 hxy
  have e1 := h1 x y
  have e2 := h2 x y
  have sgn : ∀ z, t₁ z = t₂ z ∨ t₁ z = -t₂ z := fun z => sq_eq_sq_iff_eq_or_eq_neg.1 (hs z)
  rw [div_mul_div_comm, div_eq_div_iff hxy' (mul_ne_zero hx' hy'), ← e1, ← e2]
  set A := t₂ (x * y)
  set B := t₂ (x * y⁻¹)
  have hsum : A + B ≠ 0 := by rw [e2]; exact mul_ne_zero hx' hy'
  have hprod : t₁ (x * y) + t₁ (x * y⁻¹) = A + B ∨ t₁ (x * y) + t₁ (x * y⁻¹) = -(A + B) := by
    rw [e1, e2]
    rcases sgn x with h | h <;> rcases sgn y with h' | h' <;> rw [h, h']
    · left; ring
    · right; ring
    · right; ring
    · left; ring
  rcases sgn (x * y) with ha | ha <;> rcases sgn (x * y⁻¹) with hb | hb
  · rw [ha, hb]; ring
  · have hB : B = 0 := by
      rw [ha, hb] at hprod
      rcases hprod with h | h
      · linear_combination (-1 / 2 : ℂ) * h
      · exact absurd (by linear_combination (1 / 2 : ℂ) * h : A = 0) hxy'
    rw [ha, hb, show t₂ (x * y⁻¹) = 0 from hB, hB]; ring
  · have hB : B = 0 := by
      rw [ha, hb] at hprod
      rcases hprod with h | h
      · exact absurd (by linear_combination (-1 / 2 : ℂ) * h : A = 0) hxy'
      · linear_combination (1 / 2 : ℂ) * h
    rw [ha, hb, show t₂ (x * y⁻¹) = 0 from hB, hB]; ring
  · rw [ha, hb]; ring

/-- **Two traces with the same square differ by a continuous character of order two.** -/
theorem exists_sign [TopologicalSpace G] [IsTopologicalGroup G] (c1 : Continuous t₁) (c2 : Continuous t₂) (h1 : TraceId t₁) (h2 : TraceId t₂) (hs : ∀ z, t₁ z ^ 2 = t₂ z ^ 2) (hg : Generic t₁) :
    ∃ χ : G →* ℂ, Continuous χ ∧ (∀ z, χ z ^ 2 = 1) ∧ (∀ z, t₁ z = χ z * t₂ z) ∧ ∀ z, (∀ w, t₁ (z * w) = t₁ w ∧ t₂ (z * w) = t₂ w) → χ z = 1 := by
  classical
  let c : G → ℂ := fun z => t₁ z / t₂ z
  have csq : ∀ {z}, t₁ z ≠ 0 → c z * c z = 1 := fun h => ratio_sq hs h
  have cm : ∀ {x y}, t₁ x ≠ 0 → t₁ y ≠ 0 → t₁ (x * y) ≠ 0 → c (x * y) = c x * c y := fun hx hy hxy => ratio_mul h1 h2 hs hx hy hxy
  -- the value does not depend on the neighbour
  have ind : ∀ {z w u}, t₁ w ≠ 0 → t₁ (z * w) ≠ 0 → t₁ u ≠ 0 → t₁ (z * u) ≠ 0 → t₁ (w⁻¹ * u) ≠ 0 → c (z * u) * c u = c (z * w) * c w := fun {z w u} hw hzw hu hzu hwu => by
    have e1 := cm hzw hwu (by rwa [mul_assoc, mul_inv_cancel_left])
    have e2 := cm hw hwu (by rwa [mul_inv_cancel_left])
    rw [mul_assoc, mul_inv_cancel_left] at e1
    rw [mul_inv_cancel_left] at e2
    rw [e1, e2]
    linear_combination (c (z * w) * c w) * csq hwu
  have hn : ∀ z, ∃ w, t₁ w ≠ 0 ∧ t₁ (z * w) ≠ 0 := fun z => by
    obtain ⟨u, hu⟩ := hg {1, z}
    exact ⟨u, by simpa using hu 1 (by simp), hu z (by simp)⟩
  choose n hn1 hn2 using hn
  let χ : G → ℂ := fun z => c (z * n z) * c (n z)
  have val : ∀ {z w}, t₁ w ≠ 0 → t₁ (z * w) ≠ 0 → χ z = c (z * w) * c w := fun {z w} hw hzw => by
    obtain ⟨u, hu⟩ := hg {1, z, w⁻¹, (n z)⁻¹}
    have a1 : t₁ u ≠ 0 := by simpa using hu 1 (by simp)
    have a2 := hu z (by simp)
    rw [← ind hw hzw a1 a2 (hu _ (by simp)), ind (hn1 z) (hn2 z) a1 a2 (hu _ (by simp))]
  have hmul : ∀ x y, χ (x * y) = χ x * χ y := fun x y => by
    obtain ⟨u, hu⟩ := hg {1, y, x * y}
    have a1 : t₁ u ≠ 0 := by simpa using hu 1 (by simp)
    have a2 := hu y (by simp)
    have a3 := hu (x * y) (by simp)
    rw [val a1 a3, val a1 a2, val (z := x) (w := y * u) a2 (by rwa [← mul_assoc]), ← mul_assoc x y u]
    linear_combination (-(c (x * y * u) * c u)) * csq a2
  have hone : χ 1 = 1 := by
    show c (1 * n 1) * c (n 1) = 1
    rw [one_mul]; exact csq (hn1 1)
  refine ⟨⟨⟨χ, hone⟩, hmul⟩, continuous_iff_continuousAt.2 fun z => ?_, fun z => ?_, fun z => ?_, fun z hz => ?_⟩
  · have hc : Continuous fun y => t₁ (y * n z) := c1.comp (continuous_id.mul continuous_const)
    have hc' : Continuous fun y => t₂ (y * n z) := c2.comp (continuous_id.mul continuous_const)
    have h3 : ContinuousAt (fun y => t₁ (y * n z) / t₂ (y * n z) * c (n z)) z := (hc.continuousAt.div hc'.continuousAt ((ne_iff hs _).1 (hn2 z))).mul continuousAt_const
    refine h3.congr ?_
    filter_upwards [hc.continuousAt.eventually_ne (hn2 z)] with y hy
    exact (val (hn1 z) hy).symm
  · show χ z ^ 2 = 1
    show (c (z * n z) * c (n z)) ^ 2 = 1
    linear_combination (c (n z) * c (n z)) * csq (hn2 z) + csq (hn1 z)
  · show t₁ z = χ z * t₂ z
    by_cases h0 : t₁ z = 0
    · have : t₂ z = 0 := by by_contra h; exact (ne_iff hs z).2 h h0
      rw [h0, this, mul_zero]
    · have h0' := (ne_iff hs z).1 h0
      have e : χ z = c z := by
        show c (z * n z) * c (n z) = c z
        rw [cm h0 (hn1 z) (hn2 z)]
        linear_combination (c z) * csq (hn1 z)
      rw [e]; exact (div_mul_cancel₀ _ h0').symm
  · show c (z * n z) * c (n z) = 1
    have e : c (z * n z) = c (n z) := by show t₁ _ / t₂ _ = t₁ _ / t₂ _; rw [(hz _).1, (hz _).2]
    rw [e]; exact csq (hn1 z)

end RH.DistinctWaves

end

#print axioms RH.DistinctWaves.exists_sign
