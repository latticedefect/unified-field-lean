import Vendor.Whole.Jan02.NightSpace.DefectLevel
import Vendor.Whole.Jan02.NightSpace.CrystalGrowth
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A defect in the close packing needs a least strength

**In plain words.** On the face-centred crystal a wave hops to its twelve neighbours, and the crystal's own levels end at 12. A defect at one place can hold a wave above 12 only if it is strong enough, and the least strength is between 0.68 and 12. Below it the crystal lets the wave go. This is the third dimension at work: on the line and in the plane the weakest defect holds a wave (classical, not proved here).

* **`defect`**: there is a held wave above 12 exactly when `V > Vc`, `Vc = 1 / Σ back n / 12^(n+1)`, and it has one level. **`Vc_bounds`**: `12 − 8√2 ≤ Vc < 12`.
* **`walks_home`**: the sum of the walks that come back is finite: on this crystal a random walk may never come home (Pólya).
* **`twelve`**: the steps are the crystal's twelve contacts, `Thermo47.cuboct`, in the skew frame of `RH.NightSpace.CrystalGrowth`.
* **`falls`**: the reason: `h = 1/√(|x|² + 16)` is not raised by averaging over the neighbours, at any place.

**What it teaches.** One explicit function decides it. `1/r` is balanced away from a body, and a body spread over a few steps makes it lower than balance at every place, also on the crystal; that room is what the defect has to pay.

**What it is not.** The value of `Vc` is not computed; the number 8.924 in the notes is a numerical value of the integral `1/∫ dk/(12 − λ(k))`, and that `Vc` is this integral is classical and not proved here.

**Triviality check.** `falls` is an inequality of square roots at every place, proved by a polynomial of the fourth degree above `1/√(1 + t)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightSpace.CrystalDefect

open Real RH.NightSpace.DefectLevel RH.NightSpace.CrystalGrowth

/-- The twelve steps, in the skew frame. -/
def steps : Finset (ℤ × ℤ × ℤ) :=
  {(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1), (1, -1, 0), (-1, 1, 0), (1, 0, -1), (-1, 0, 1), (0, 1, -1), (0, -1, 1)}

/-- **The steps are the twelve contacts of the crystal.** -/
theorem twelve : steps.card = 12 ∧ steps.image skew = Thermo47.cuboct := by decide

theorem steps_neg : ∀ s ∈ steps, -s ∈ steps := by decide

/-- The squared distance from the origin, in the crystal's own coordinates. -/
def far (x : ℤ × ℤ × ℤ) : ℝ := ((x.1 : ℝ) + x.2.1) ^ 2 + ((x.1 : ℝ) + x.2.2) ^ 2 + ((x.2.1 : ℝ) + x.2.2) ^ 2

theorem far_eq (x : ℤ × ℤ × ℤ) : far x = (Thermo47.nrm (skew x) : ℝ) := by
  simp [far, Thermo47.nrm, skew]

/-- The function that averaging does not raise. -/
def soft (x : ℤ × ℤ × ℤ) : ℝ := 1 / √(far x + 16)

theorem far_nonneg (x : ℤ × ℤ × ℤ) : 0 ≤ far x := by unfold far; positivity

theorem soft_pos (x : ℤ × ℤ × ℤ) : 0 < soft x := by
  have := far_nonneg x
  unfold soft; positivity

/-- A polynomial above `1/√(1 + t)`. -/
def above (t : ℝ) : ℝ := 1 - t / 2 + 3 / 8 * t ^ 2 - 5 / 16 * t ^ 3 + 9 / 16 * t ^ 4

theorem root_le {t : ℝ} (h1 : -(1 / 2) ≤ t) (h2 : t ≤ 1 / 2) : 1 / √(1 + t) ≤ above t := by
  have p : 0 < 1 + t := by linarith
  have t2 : t ^ 2 ≤ 1 / 4 := by nlinarith
  have t2' : 0 ≤ t ^ 2 := sq_nonneg t
  have t3 : t ^ 3 ≤ 1 / 8 := by nlinarith [mul_nonneg t2' (sub_nonneg.2 h2)]
  have t3' : -(1 / 8) ≤ t ^ 3 := by nlinarith [mul_nonneg t2' (sub_nonneg.2 h1)]
  have t4 : t ^ 4 ≤ 1 / 16 := by nlinarith
  have t4' : 0 ≤ t ^ 4 := by positivity
  have t5' : -(1 / 32) ≤ t ^ 5 := by nlinarith [mul_nonneg t4' (sub_nonneg.2 h1)]
  have o : 0 < above t := by unfold above; linarith
  have q : 1 ≤ (1 + t) * above t ^ 2 := by
    have e : (1 + t) * above t ^ 2 - 1 = t ^ 4 * (37 / 64 + 25 / 32 * t - 71 / 256 * t ^ 2 + 43 / 256 * t ^ 3 - 9 / 256 * t ^ 4 + 81 / 256 * t ^ 5) := by
      unfold above; ring
    have k : 0 ≤ t ^ 4 * (37 / 64 + 25 / 32 * t - 71 / 256 * t ^ 2 + 43 / 256 * t ^ 3 - 9 / 256 * t ^ 4 + 81 / 256 * t ^ 5) := mul_nonneg t4' (by linarith)
    linarith
  rw [div_le_iff₀ (Real.sqrt_pos.2 p), ← Real.sqrt_sq o.le, ← Real.sqrt_mul (sq_nonneg _)]
  rw [Real.one_le_sqrt]; linarith

/-- One neighbour, at the slope `m`. -/
theorem soft_step {R m : ℝ} (hR : 0 < R) (h1 : -(R / 2) ≤ 2 + 2 * m) (h2 : 2 + 2 * m ≤ R / 2) : 1 / √(R + (2 + 2 * m)) ≤ 1 / √R * above ((2 + 2 * m) / R) := by
  have e : R + (2 + 2 * m) = R * (1 + (2 + 2 * m) / R) := by field_simp
  have k : 1 / √(R * (1 + (2 + 2 * m) / R)) = 1 / √R * (1 / √(1 + (2 + 2 * m) / R)) := by rw [Real.sqrt_mul hR.le, one_div_mul_one_div]
  rw [e, k]
  have := root_le (t := (2 + 2 * m) / R) (by rw [le_div_iff₀ hR]; linarith) (by rw [div_le_iff₀ hR]; linarith)
  exact mul_le_mul_of_nonneg_left this (by positivity)

theorem slope_ok {q m : ℝ} (h : m ^ 2 ≤ 2 * q) : -((q + 16) / 2) ≤ 2 + 2 * m ∧ 2 + 2 * m ≤ (q + 16) / 2 := by
  constructor <;> nlinarith [sq_nonneg (m - 4), sq_nonneg (m + 4)]

/-- The sum of the polynomial over the twelve neighbours. -/
theorem over_sum (X Y Z : ℝ) :
    above ((2 + 2 * (X + Y)) / (X ^ 2 + Y ^ 2 + Z ^ 2 + 16)) + above ((2 + 2 * -(X + Y)) / (X ^ 2 + Y ^ 2 + Z ^ 2 + 16)) +
    above ((2 + 2 * (X + Z)) / (X ^ 2 + Y ^ 2 + Z ^ 2 + 16)) + above ((2 + 2 * -(X + Z)) / (X ^ 2 + Y ^ 2 + Z ^ 2 + 16)) +
    above ((2 + 2 * (Y + Z)) / (X ^ 2 + Y ^ 2 + Z ^ 2 + 16)) + above ((2 + 2 * -(Y + Z)) / (X ^ 2 + Y ^ 2 + Z ^ 2 + 16)) +
    above ((2 + 2 * (Y - Z)) / (X ^ 2 + Y ^ 2 + Z ^ 2 + 16)) + above ((2 + 2 * -(Y - Z)) / (X ^ 2 + Y ^ 2 + Z ^ 2 + 16)) +
    above ((2 + 2 * (X - Z)) / (X ^ 2 + Y ^ 2 + Z ^ 2 + 16)) + above ((2 + 2 * -(X - Z)) / (X ^ 2 + Y ^ 2 + Z ^ 2 + 16)) +
    above ((2 + 2 * (X - Y)) / (X ^ 2 + Y ^ 2 + Z ^ 2 + 16)) + above ((2 + 2 * -(X - Y)) / (X ^ 2 + Y ^ 2 + Z ^ 2 + 16)) ≤ 12 := by
  have hq : 0 ≤ X ^ 2 + Y ^ 2 + Z ^ 2 := by positivity
  have hR : 0 < X ^ 2 + Y ^ 2 + Z ^ 2 + 16 := by positivity
  obtain ⟨R, hRd⟩ : ∃ R, R = X ^ 2 + Y ^ 2 + Z ^ 2 + 16 := ⟨_, rfl⟩
  have B : 8 * (X ^ 4 + Y ^ 4 + Z ^ 4) + 24 * (X ^ 2 * Y ^ 2 + X ^ 2 * Z ^ 2 + Y ^ 2 * Z ^ 2) ≤ 32 / 3 * (R - 16) ^ 2 := by
    rw [hRd]; nlinarith [sq_nonneg (X ^ 2 - Y ^ 2), sq_nonneg (X ^ 2 - Z ^ 2), sq_nonneg (Y ^ 2 - Z ^ 2)]
  rw [← hRd] at hR ⊢
  have hR16 : 16 ≤ R := by linarith
  have pair : ∀ m : ℝ, above ((2 + 2 * m) / R) + above ((2 + 2 * -m) / R) = 2 - 2 / R + 3 / 8 * (8 + 8 * m ^ 2) / R ^ 2 - 5 / 16 * (16 + 48 * m ^ 2) / R ^ 3 + 9 / 16 * (32 + 192 * m ^ 2 + 32 * m ^ 4) / R ^ 4 := fun m => by
    unfold above; field_simp; ring
  have tot : 12 - 12 / R + 3 / 8 * (48 + 32 * (R - 16)) / R ^ 2 - 5 / 16 * (96 + 192 * (R - 16)) / R ^ 3 + 9 / 16 * (192 + 768 * (R - 16) + 16 * (8 * (X ^ 4 + Y ^ 4 + Z ^ 4) + 24 * (X ^ 2 * Y ^ 2 + X ^ 2 * Z ^ 2 + Y ^ 2 * Z ^ 2))) / R ^ 4 ≤ 12 := by
    have k : 12 - 12 / R + 3 / 8 * (48 + 32 * (R - 16)) / R ^ 2 - 5 / 16 * (96 + 192 * (R - 16)) / R ^ 3 + 9 / 16 * (192 + 768 * (R - 16) + 16 * (8 * (X ^ 4 + Y ^ 4 + Z ^ 4) + 24 * (X ^ 2 * Y ^ 2 + X ^ 2 * Z ^ 2 + Y ^ 2 * Z ^ 2))) / R ^ 4 - 12 =
        (-12 * R ^ 3 + 3 / 8 * (48 + 32 * (R - 16)) * R ^ 2 - 5 / 16 * (96 + 192 * (R - 16)) * R + 9 / 16 * (192 + 768 * (R - 16) + 16 * (8 * (X ^ 4 + Y ^ 4 + Z ^ 4) + 24 * (X ^ 2 * Y ^ 2 + X ^ 2 * Z ^ 2 + Y ^ 2 * Z ^ 2)))) / R ^ 4 := by
      field_simp; ring
    have n : -12 * R ^ 3 + 3 / 8 * (48 + 32 * (R - 16)) * R ^ 2 - 5 / 16 * (96 + 192 * (R - 16)) * R + 9 / 16 * (192 + 768 * (R - 16) + 16 * (8 * (X ^ 4 + Y ^ 4 + Z ^ 4) + 24 * (X ^ 2 * Y ^ 2 + X ^ 2 * Z ^ 2 + Y ^ 2 * Z ^ 2))) ≤ 0 := by
      nlinarith [mul_self_nonneg (R - 16)]
    have := div_nonpos_of_nonpos_of_nonneg n (by positivity : 0 ≤ R ^ 4)
    linarith
  refine le_trans (le_of_eq ?_) tot
  have p1 := pair (X + Y)
  have p2 := pair (X + Z)
  have p3 := pair (Y + Z)
  have p4 := pair (Y - Z)
  have p5 := pair (X - Z)
  have p6 := pair (X - Y)
  have hq' : R - 16 = X ^ 2 + Y ^ 2 + Z ^ 2 := by rw [hRd]; ring
  rw [hq']
  linear_combination p1 + p2 + p3 + p4 + p5 + p6

theorem hop_steps (u : ℤ × ℤ × ℤ → ℝ) (a b c : ℤ) : hop steps u (a, b, c) =
    u (a + 1, b, c) + u (a - 1, b, c) + u (a, b + 1, c) + u (a, b - 1, c) + u (a, b, c + 1) + u (a, b, c - 1) + u (a + 1, b - 1, c) + u (a - 1, b + 1, c) +
      u (a + 1, b, c - 1) + u (a - 1, b, c + 1) + u (a, b + 1, c - 1) + u (a, b - 1, c + 1) := by
  rw [hop, steps]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Prod.mk_add_mk, add_zero, ← sub_eq_add_neg]
  ring

/-- **Averaging over the twelve neighbours does not raise `1/√(|x|² + 16)`.** -/
theorem falls (x : ℤ × ℤ × ℤ) : hop steps soft x ≤ steps.card * soft x := by
  obtain ⟨a, b, c⟩ := x
  rw [twelve.1, hop_steps]
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = a + b := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = a + c := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = b + c := ⟨_, rfl⟩
  have hR : 0 < X ^ 2 + Y ^ 2 + Z ^ 2 + 16 := by positivity
  have step : ∀ (p : ℤ × ℤ × ℤ) (m : ℝ), far p + 16 = X ^ 2 + Y ^ 2 + Z ^ 2 + 16 + (2 + 2 * m) → m ^ 2 ≤ 2 * (X ^ 2 + Y ^ 2 + Z ^ 2) →
      soft p ≤ 1 / √(X ^ 2 + Y ^ 2 + Z ^ 2 + 16) * above ((2 + 2 * m) / (X ^ 2 + Y ^ 2 + Z ^ 2 + 16)) := fun p m e h => by
    rw [soft, e]
    exact soft_step hR (slope_ok h).1 (slope_ok h).2
  have here : soft (a, b, c) = 1 / √(X ^ 2 + Y ^ 2 + Z ^ 2 + 16) := by rw [soft, far, hX, hY, hZ]
  have s1 := step (a + 1, b, c) (X + Y) (by simp only [far, hX, hY, hZ]; push_cast; ring) (by nlinarith [sq_nonneg (X - Y), sq_nonneg Z])
  have s2 := step (a - 1, b, c) (-(X + Y)) (by simp only [far, hX, hY, hZ]; push_cast; ring) (by nlinarith [sq_nonneg (X - Y), sq_nonneg Z])
  have s3 := step (a, b + 1, c) (X + Z) (by simp only [far, hX, hY, hZ]; push_cast; ring) (by nlinarith [sq_nonneg (X - Z), sq_nonneg Y])
  have s4 := step (a, b - 1, c) (-(X + Z)) (by simp only [far, hX, hY, hZ]; push_cast; ring) (by nlinarith [sq_nonneg (X - Z), sq_nonneg Y])
  have s5 := step (a, b, c + 1) (Y + Z) (by simp only [far, hX, hY, hZ]; push_cast; ring) (by nlinarith [sq_nonneg (Y - Z), sq_nonneg X])
  have s6 := step (a, b, c - 1) (-(Y + Z)) (by simp only [far, hX, hY, hZ]; push_cast; ring) (by nlinarith [sq_nonneg (Y - Z), sq_nonneg X])
  have s7 := step (a + 1, b - 1, c) (Y - Z) (by simp only [far, hX, hY, hZ]; push_cast; ring) (by nlinarith [sq_nonneg (Y + Z), sq_nonneg X])
  have s8 := step (a - 1, b + 1, c) (-(Y - Z)) (by simp only [far, hX, hY, hZ]; push_cast; ring) (by nlinarith [sq_nonneg (Y + Z), sq_nonneg X])
  have s9 := step (a + 1, b, c - 1) (X - Z) (by simp only [far, hX, hY, hZ]; push_cast; ring) (by nlinarith [sq_nonneg (X + Z), sq_nonneg Y])
  have s10 := step (a - 1, b, c + 1) (-(X - Z)) (by simp only [far, hX, hY, hZ]; push_cast; ring) (by nlinarith [sq_nonneg (X + Z), sq_nonneg Y])
  have s11 := step (a, b + 1, c - 1) (X - Y) (by simp only [far, hX, hY, hZ]; push_cast; ring) (by nlinarith [sq_nonneg (X + Y), sq_nonneg Z])
  have s12 := step (a, b - 1, c + 1) (-(X - Y)) (by simp only [far, hX, hY, hZ]; push_cast; ring) (by nlinarith [sq_nonneg (X + Y), sq_nonneg Z])
  have t := mul_le_mul_of_nonneg_left (over_sum X Y Z) (by positivity : 0 ≤ 1 / √(X ^ 2 + Y ^ 2 + Z ^ 2 + 16))
  rw [here]
  push_cast
  linear_combination t + s1 + s2 + s3 + s4 + s5 + s6 + s7 + s8 + s9 + s10 + s11 + s12

/-- At the defect there is room: `12 − 8√2`. -/
theorem room : hop steps soft 0 ≤ (steps.card - (12 - 8 * √2)) * soft 0 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have p2 : 0 < √2 := by positivity
  have e16 : √(16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have e18 : √(18 : ℝ) = 3 * √2 := by
    rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have z : soft 0 = 1 / 4 := by simp only [soft, far, Prod.fst_zero, Prod.snd_zero]; norm_num [e16]
  have n : hop steps soft (0, 0, 0) = 12 * (1 / (3 * √2)) := by
    rw [hop_steps, ← e18]
    simp only [soft, far]
    norm_num
    ring
  have n' : hop steps soft 0 = 12 * (1 / (3 * √2)) := n
  rw [n', z, twelve.1]
  have : 1 / (3 * √2) = √2 / 6 := by field_simp; linarith
  rw [this]; push_cast; linarith

theorem room_pos : 0 < 12 - 8 * √2 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

/-- **The least strength of a defect in the close packing.** -/
def Vc : ℝ := strength steps

/-- **The walks that come back have a finite sum.** -/
theorem walks_home : Summable fun n : ℕ => back steps n / (12 : ℝ) ^ (n + 1) := by
  have h := comes_home steps_neg soft_pos falls room_pos room (by decide)
  rw [twelve.1] at h; exact_mod_cast h

/-- **Between 0.68 and 12.** -/
theorem Vc_bounds : 12 - 8 * √2 ≤ Vc ∧ Vc < 12 := by
  have h := strength_bounds steps_neg soft_pos falls room_pos room (by decide)
  rw [twelve.1] at h; exact_mod_cast h

/-- **A defect holds a wave above the crystal's levels exactly when it is stronger than `Vc`**, and then at one level. -/
theorem defect (V : ℝ) : ((∃ E, 12 < E ∧ Bound steps V E) ↔ Vc < V) ∧ (Vc < V → ∃! E, 12 < E ∧ Bound steps V E) := by
  have a := least steps_neg soft_pos falls room_pos room (by decide) V
  have b := fun h => one_level steps_neg soft_pos falls room_pos room (by decide) (V := V) h
  rw [twelve.1] at a b
  exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩

end RH.NightSpace.CrystalDefect

#print axioms RH.NightSpace.CrystalDefect.twelve
#print axioms RH.NightSpace.CrystalDefect.falls
#print axioms RH.NightSpace.CrystalDefect.room
#print axioms RH.NightSpace.CrystalDefect.walks_home
#print axioms RH.NightSpace.CrystalDefect.Vc_bounds
#print axioms RH.NightSpace.CrystalDefect.defect
