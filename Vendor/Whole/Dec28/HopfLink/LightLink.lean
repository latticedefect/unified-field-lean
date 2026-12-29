import Vendor.Whole.Dec28.HopfLink.GaussLink
import Vendor.Whole.Dec28.RadiationEntropy.LightHands

/-!
# The hand of light is the linking number of its lines

Tom, 2026-12-28: "Prove the Hopf circles are linked once".

The lowest light on a closed universe is the field `x ↦ M x` (`RH.RadiationEntropy.hopf_light`), its lines are the circles `hline M x`, and its hand is the sign of its curl (`hopf_hand`).

* `lines_of_light`: a unit `M` of Hopf's fibration is a mode of light at the lowest frequency.
* **`light_hand_is_linking`**: `curl V = −2 · L · V`, `L` the linking number of any two of its lines. So left-handed light, `curl V = 2 V`, has the linking number `−1`, and right-handed light `1`.
* `handM s`, the two fields drawn on the Turok page, and their linking numbers (`handM_link`): the statements above are not empty.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HopfLink

open Matrix RH.RadiationEntropy

variable {M : Matrix (Fin 4) (Fin 4) ℝ}

theorem lines_of_light (hM : IsHopf M) : linField M ∈ lightModes 1 := hopf_light fun i j => hM.ent j i

theorem curl_pf (hM : IsHopf M) : curl (linField M) = (-2 * pf M) • linField M := by
  obtain ⟨e1, e2, e3, -, e5, -⟩ := hM.entries
  have h := hopf_hand (M := M) (fun i j => hM.ent j i) (s := -pf M) (by rw [e1]; ring) (by rw [hM.ent 1 3, e2]; ring) (by rw [e3]; ring) (by linear_combination e5)
  rw [h]; congr 1; ring

/-- **The hand of the light is the linking number of its lines.** -/
theorem light_hand_is_linking (hM : IsHopf M) {x y : Fin 4 → ℝ} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hxy : ∀ t u, hline M x t ≠ hline M y u) (hp : ∀ t, hline M x t ≠ pole)
    (hq : ∀ t, hline M y t ≠ pole) : curl (linField M) = (-2 * gaussLink (fun t => st (hline M x t)) (fun u => st (hline M y u))) • linField M := by
  rw [hopf_gauss hM hx hy hxy hp hq, curl_pf hM]

/-- The fields of the picture: `s = 1` left, `s = −1` right. -/
def handM (s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, -s; 0, 0, s, 0]

theorem handM_hopf {s : ℝ} (hs : s * s = 1) : IsHopf (handM s) := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [handM]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [handM, Matrix.mul_apply, Fin.sum_univ_four, hs]

theorem handM_pf (s : ℝ) : pf (handM s) = -s := by simp [pf, handM]

/-- **Two circles of the picture**: the one through `(1, 0, 0, 0)` and any other that misses the point at infinity are linked `−s` times. -/
theorem handM_link {s : ℝ} (hs : s * s = 1) {y : Fin 4 → ℝ} (hy : y ⬝ᵥ y = 1) (h1 : y 0 ≠ 0 ∨ y 1 ≠ 0) (h2 : y 2 ≠ 0 ∨ y 3 ≠ 0) :
    gaussLink (fun t => RH.HopfLink.st (hline (handM s) ![1, 0, 0, 0] t)) (fun u => RH.HopfLink.st (hline (handM s) y u)) = -s := by
  have c : ∀ (v : Fin 4 → ℝ) t, hline (handM s) v t 0 = Real.cos t * v 0 + Real.sin t * v 1 ∧ hline (handM s) v t 1 = Real.cos t * v 1 - Real.sin t * v 0 ∧
      hline (handM s) v t 2 = Real.cos t * v 2 - Real.sin t * (s * v 3) ∧ hline (handM s) v t 3 = Real.cos t * v 3 + Real.sin t * (s * v 2) := fun v t => by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [hline, handM, dotProduct, Fin.sum_univ_four] <;> ring
  have sc := fun t => Real.sin_sq_add_cos_sq t
  rw [← handM_pf s]
  refine hopf_gauss (handM_hopf hs) (by simp) hy (fun t u h => ?_) (fun t h => ?_) fun u h => ?_
  · -- the first circle has no part in the last two directions
    have a := congrFun h 2
    have b := congrFun h 3
    rw [(c _ _).2.2.1, (c _ _).2.2.1] at a
    rw [(c _ _).2.2.2, (c _ _).2.2.2] at b
    simp at a b
    have e2 : y 2 = 0 := by linear_combination (-(Real.cos u)) * a - Real.sin u * s * b - y 2 * sc u - Real.sin u ^ 2 * y 2 * hs
    have e3 : y 3 = 0 := by linear_combination (Real.sin u * s) * a - Real.cos u * b - y 3 * sc u - Real.sin u ^ 2 * y 3 * hs
    rcases h2 with h2 | h2
    · exact h2 e2
    · exact h2 e3
  · have a := congrFun h 3
    rw [(c _ _).2.2.2] at a
    simp [pole] at a
  · have a := congrFun h 0
    have b := congrFun h 1
    rw [(c _ _).1] at a
    rw [(c _ _).2.1] at b
    simp [pole] at a b
    have e0 : y 0 = 0 := by linear_combination Real.cos u * a - Real.sin u * b - y 0 * sc u
    have e1 : y 1 = 0 := by linear_combination Real.sin u * a + Real.cos u * b - y 1 * sc u
    rcases h1 with h1 | h1
    · exact h1 e0
    · exact h1 e1

end RH.HopfLink
