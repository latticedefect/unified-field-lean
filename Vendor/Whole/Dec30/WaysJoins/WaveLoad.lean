import Vendor.Whole.Dec30.WaysJoins.WaveForm

/-!
# The stress of a pair of waves

Tom, 2026-12-31: "Prove a long wave loads the lattice by its energy, as light does; position conditions later".

* `einForm`: Einstein's quadratic form of two waves on flat space, minus what the pair gives to `√g R` at second order; **`waveStress`**: its stress (the symmetric part; only sums with a symmetric `H` are used); **`waveStress_null`**: `½ (h₁·h₂) k_a k_b` for a null wave, transverse and traceless.
* **`simplices_stress`**: a sum over the 24 simplices of a site, over every edge and every two edges of each, with the whole numbers of `bothT`, is `−2304 Σ H_ab τ_ab`. It holds for all symmetric tables `H`, `h₁`, `h₂` and all `κ`, over any field of characteristic 0; the orders 0 and 1 in `κ` vanish.

Sixth of the seven files of `LongWaveLoad.lean`; the statement for the lattice, and what it teaches, is there.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix Filter Topology Asymptotics
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. The stress of a pair of waves -/

section
variable {R : Type*} [Field R]

/-- `h k`. -/
def act (h : Fin 4 → Fin 4 → R) (k : Fin 4 → R) (a : Fin 4) : R := ∑ c, h a c * k c

/-- `k · l`. -/
def dots (k l : Fin 4 → R) : R := ∑ a, k a * l a

/-- The trace. -/
def tr4 (h : Fin 4 → Fin 4 → R) : R := ∑ a, h a a

/-- `h₁ · h₂`. -/
def pair4 (h₁ h₂ : Fin 4 → Fin 4 → R) : R := ∑ a, ∑ b, h₁ a b * h₂ a b

/-- **Einstein's quadratic form** of two waves `h₁ e^{ik·x}` and `h₂ e^{−ik·x}` on flat space. -/
def einForm (h₁ h₂ : Fin 4 → Fin 4 → R) (k : Fin 4 → R) : R :=
  -dots (act h₁ k) (act h₂ k) + dots k k * pair4 h₁ h₂ / 2 + tr4 h₁ * dots k (act h₂ k) / 2 + tr4 h₂ * dots k (act h₁ k) / 2 - dots k k * (tr4 h₁ * tr4 h₂) / 2

/-- **The stress of the pair**: what its form loses when the ground is stretched (`einForm_stretch`). -/
def waveStress (h₁ h₂ : Fin 4 → Fin 4 → R) (k : Fin 4 → R) (a b : Fin 4) : R :=
  -(act h₁ k a * act h₂ k b + act h₁ (act h₂ k) a * k b + act h₂ (act h₁ k) a * k b) + k a * k b * pair4 h₁ h₂ / 2 + dots k k * ∑ c, h₁ a c * h₂ c b
    + h₁ a b * dots k (act h₂ k) / 2 + tr4 h₁ * (act h₂ k a * k b) + h₂ a b * dots k (act h₁ k) / 2 + tr4 h₂ * (act h₁ k a * k b)
    - k a * k b * (tr4 h₁ * tr4 h₂) / 2 - dots k k * (h₁ a b * tr4 h₂) / 2 - dots k k * (tr4 h₁ * h₂ a b) / 2 - if a = b then einForm h₁ h₂ k / 2 else 0

/-- **For a null wave that is transverse and traceless the stress is light's**: `½ (h₁·h₂) k_a k_b`. -/
theorem waveStress_null {h₁ h₂ : Fin 4 → Fin 4 → R} {k : Fin 4 → R} (n : dots k k = 0) (t₁ : ∀ a, act h₁ k a = 0) (t₂ : ∀ a, act h₂ k a = 0) (s₁ : tr4 h₁ = 0) (s₂ : tr4 h₂ = 0) (a b : Fin 4) :
    waveStress h₁ h₂ k a b = pair4 h₁ h₂ / 2 * (k a * k b) := by
  have z₁ : act h₁ k = 0 := funext t₁
  have z₂ : act h₂ k = 0 := funext t₂
  have o : ∀ h : Fin 4 → Fin 4 → R, act h 0 = 0 := fun h => by funext a; simp [act]
  have d : dots k 0 = 0 := by simp [dots]
  have d' : dots (0 : Fin 4 → R) 0 = 0 := by simp [dots]
  have e : einForm h₁ h₂ k = 0 := by rw [einForm, z₁, z₂, n, s₁, s₂, d, d']; ring
  rw [waveStress, e, z₁, z₂, o, o, d, n, s₁, s₂]; simp; ring
end

/-! ## 2. The two sides as sums -/

section
variable {R : Type*} [Field R] [CharZero R]

theorem right_val {H h₁ h₂ : Fin 4 → Fin 4 → R} (sH : ∀ a b, H a b = H b a) (s₁ : ∀ a b, h₁ a b = h₁ b a) (s₂ : ∀ a b, h₂ a b = h₂ b a) (α β γ : R) (κ : Fin 4 → R) :
    rightT.val (ten H) (ten h₁) (ten h₂) (places α β γ κ) = 2304 * γ * ∑ a, ∑ b, H a b * waveStress h₁ h₂ κ a b := by
  have w : ∑ a, ∑ b, H a b * waveStress h₁ h₂ κ a b = ∑ a, ∑ b, H a b * (waveStress h₁ h₂ κ a b + if a = b then einForm h₁ h₂ κ / 2 else 0) - ∑ a, H a a * (einForm h₁ h₂ κ / 2) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
    have : H a a * (einForm h₁ h₂ κ / 2) = ∑ b, H a b * if a = b then einForm h₁ h₂ κ / 2 else 0 := by simp
    rw [this, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun b _ => by ring
  simp only [Quad.val, rightT, List.map_append, List.sum_append, sum_flat_fin, sum_map_fin, dot_unit, List.map_map, Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, ten_ix sH, ten_ix s₁, ten_ix s₂, places_jx]
  rw [w, mul_sub, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [waveStress, sub_add_cancel]
    simp only [act, dots, tr4, pair4, Fin.sum_univ_four]; push_cast; ring
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp only [einForm, act, dots, tr4, pair4, Fin.sum_univ_four]; push_cast; ring

/-- The vertices of the simplex `σ`. -/
abbrev Sx := Fin 3 × Fin 2 × Fin 2 × Fin 2
def vx (σ : Sx) : Fin 5 → V4 := vert σ.1 σ.2.1 σ.2.2.1 σ.2.2.2

theorem left_val {H h₁ h₂ : Fin 4 → Fin 4 → R} (sH : ∀ a b, H a b = H b a) (s₁ : ∀ a b, h₁ a b = h₁ b a) (s₂ : ∀ a b, h₂ a b = h₂ b a) (α β γ : R) (κ : Fin 4 → R) :
    leftT.val (ten H) (ten h₁) (ten h₂) (places α β γ κ) = ∑ σ : Sx, ∑ e, ∑ x, ∑ y, (bothT e x y : R) * (len2 H (vx σ (pr e).2 - vx σ (pr e).1) * (len2 h₁ (vx σ (pr x).2 - vx σ (pr x).1) * (len2 h₂ (vx σ (pr y).2 - vx σ (pr y).1)
      * fourPhases α β γ (climb κ (vx σ (pr x).1)) (climb κ (vx σ (pr x).2)) (climb κ (vx σ (pr y).1)) (climb κ (vx σ (pr y).2))))) := by
  simp only [Quad.val, leftT, sum_flat_fin, sum_map_fin, List.map_map, Function.comp_def, dot_mono sH, dot_mono s₁, dot_mono s₂, dot_phase, Fintype.sum_prod_type, Finset.mul_sum, vx]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  ring

/-- **The identity**: a sum over the 24 simplices of a site, and Einstein's stress. -/
theorem simplices_stress {H h₁ h₂ : Fin 4 → Fin 4 → R} (sH : ∀ a b, H a b = H b a) (s₁ : ∀ a b, h₁ a b = h₁ b a) (s₂ : ∀ a b, h₂ a b = h₂ b a) (α β γ : R) (κ : Fin 4 → R) :
    ∑ σ : Sx, ∑ e, ∑ x, ∑ y, (bothT e x y : R) * (len2 H (vx σ (pr e).2 - vx σ (pr e).1) * (len2 h₁ (vx σ (pr x).2 - vx σ (pr x).1) * (len2 h₂ (vx σ (pr y).2 - vx σ (pr y).1)
      * fourPhases α β γ (climb κ (vx σ (pr x).1)) (climb κ (vx σ (pr x).2)) (climb κ (vx σ (pr y).1)) (climb κ (vx σ (pr y).2))))) = -(2304 * γ * ∑ a, ∑ b, H a b * waveStress h₁ h₂ κ a b) := by
  have := form_zero (ten H) (ten h₁) (ten h₂) (places α β γ κ)
  rw [left_val sH s₁ s₂, right_val sH s₁ s₂] at this
  exact eq_neg_of_add_eq_zero_left this
end

end RH.WaysJoins
