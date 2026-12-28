import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Common

/-!
# Relative colours round a closed path, in any group

`rel W₁ g W₂ = W₁⁻¹ g W₂`, the relative colour of two frames across a link `g`; `deficit h r = h r⁻¹ h⁻¹ r`, the deficit of a turn `r` against it. Used in `Deficit`, whose header has what it is for.

* `deficit_eq_one`: no deficit exactly when the two commute. `light_balanced`: none where all colours commute.
* **`rel_round`**: along a path the relative colours multiply to the holonomy, for any frames. **`balanced_round`**: round a closed path, frames with no relative colour exist exactly when the holonomy is one.
* **`free_round_iff`**: a turn can go round free exactly when it commutes with a conjugate of the holonomy.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CarriedColour

/-! ## Relative colours round a closed path, in any group -/

section group

variable {K : Type*} [Group K]

/-- The relative colour of two frames, with the link `g` between them. -/
def rel (W₁ g W₂ : K) : K := W₁⁻¹ * g * W₂

/-- The deficit of the turn `r` against the relative colour `h`. -/
def deficit (h r : K) : K := h * r⁻¹ * h⁻¹ * r

theorem deficit_eq_one {h r : K} : deficit h r = 1 ↔ h * r = r * h := by
  unfold deficit
  constructor
  · intro e
    have e2 : r * h = r * (h * r⁻¹ * h⁻¹ * r) * r⁻¹ * h * r := by group
    rw [e2, e]; group
  · intro e
    rw [show h * r⁻¹ * h⁻¹ * r = h * (h * r)⁻¹ * r by group, e]; group

/-- **Where all colours commute there is no deficit.** -/
theorem light_balanced {A : Type*} [CommGroup A] (h r : A) : deficit h r = 1 := deficit_eq_one.2 (mul_comm h r)

/-- The product of the links `0, …, n − 1`. -/
def round (g : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 => round g n * g n

/-- **The relative colours along a path multiply to its holonomy**, seen in the frames at the ends. -/
theorem rel_round (g W : ℕ → K) (n : ℕ) : round (fun k => rel (W k) (g k) (W (k + 1))) n = (W 0)⁻¹ * round g n * W n := by
  induction n with
  | zero => simp [round]
  | succ n ih =>
    show round (fun k => rel (W k) (g k) (W (k + 1))) n * rel (W n) (g n) (W (n + 1)) = (W 0)⁻¹ * (round g n * g n) * W (n + 1)
    rw [ih, rel]; group

theorem round_one {g : ℕ → K} : ∀ {n : ℕ}, (∀ k < n, g k = 1) → round g n = 1
  | 0, _ => rfl
  | n + 1, h => by rw [round, round_one fun k hk => h k (by omega), h n (by omega), one_mul]

/-- **Frames with no relative colour round a closed path exist exactly when the holonomy is one**: the deficit is the curvature. -/
theorem balanced_round (g : ℕ → K) (n : ℕ) : (∃ W : ℕ → K, W n = W 0 ∧ ∀ k < n, rel (W k) (g k) (W (k + 1)) = 1) ↔ round g n = 1 := by
  constructor
  · rintro ⟨W, hW, h⟩
    have e := rel_round g W n
    rw [round_one h, hW] at e
    calc round g n = W 0 * ((W 0)⁻¹ * round g n * W 0) * (W 0)⁻¹ := by group
      _ = 1 := by rw [← e]; group
  · intro h
    exact ⟨fun k => (round g k)⁻¹, by simp [h, round], fun k _ => by simp only [rel, round]; group⟩

theorem round_commute {g : ℕ → K} {r : K} : ∀ {n : ℕ}, (∀ k < n, Commute (g k) r) → Commute (round g n) r
  | 0, _ => Commute.one_left r
  | n + 1, h => (round_commute fun k hk => h k (by omega)).mul_left (h n (by omega))

/-- **A turn can go round a closed path free exactly when it commutes with a conjugate of the holonomy.** -/
theorem free_round_iff (g : ℕ → K) {n : ℕ} (hn : 0 < n) (r : K) :
    (∃ W : ℕ → K, W n = W 0 ∧ ∀ k < n, Commute (rel (W k) (g k) (W (k + 1))) r) ↔ ∃ c : K, Commute (c⁻¹ * round g n * c) r := by
  constructor
  · rintro ⟨W, hW, h⟩
    refine ⟨W 0, ?_⟩
    have e := rel_round g W n
    rw [hW] at e
    exact e ▸ round_commute h
  · rintro ⟨c, hc⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨fun k => if k = m + 1 then c else (round g k)⁻¹ * c, by simp [round], fun k hk => ?_⟩
    by_cases h : k = m
    · subst h
      have e : rel ((round g k)⁻¹ * c) (g k) c = c⁻¹ * round g (k + 1) * c := by simp only [rel, round]; group
      simpa [e] using hc
    · have h1 : k ≠ m + 1 := by omega
      have h2 : k + 1 ≠ m + 1 := by omega
      have e : rel ((round g k)⁻¹ * c) (g k) ((round g (k + 1))⁻¹ * c) = 1 := by simp only [rel, round]; group
      simp only [h1, h2, if_false, e]
      exact Commute.one_left r

end group

end RH.CarriedColour

end

#print axioms RH.CarriedColour.light_balanced
#print axioms RH.CarriedColour.rel_round
#print axioms RH.CarriedColour.balanced_round
#print axioms RH.CarriedColour.free_round_iff
