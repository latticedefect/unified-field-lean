import Vendor.Whole.Jan01.PairWaves.TideRicci

/-!
# What the drag of the others does to the drag of a spin

**Draft of 2027-01-02, not built yet**: nothing here is proved until it compiles. It is not in `Vendor.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PairWaves

open Filter Topology RH.GravityLaw RH.GravityLaw.Linearised RH.GravityLaw.Calculus

/-! ## 1. Fields that stand still -/

/-- A field that has only a drag `v` between time and space. -/
def offM (v : Fin 4 → ℝ) : Mat4 := Matrix.of fun a b => if a = 0 then (if b = 0 then 0 else v b) else if b = 0 then v a else 0

/-- The second changes of the product `a_i A_j + A_i a_j` of two drags, where `a` is the drag in `g`. -/
def prodD (g₀ : Mat4) (g₁ : Fin 4 → Mat4) (g₂ : Fin 4 → Fin 4 → Mat4) (A : Fin 4 → ℝ) (P : Fin 4 → Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → Fin 4 → ℝ) (x y a b : Fin 4) : ℝ :=
  if a = 0 then 0 else if b = 0 then 0 else
    (g₀ 0 a * Q x y b + g₁ x 0 a * P y b + g₁ y 0 a * P x b + g₂ x y 0 a * A b) + (g₀ 0 b * Q x y a + g₁ x 0 b * P y a + g₁ y 0 b * P x a + g₂ x y 0 b * A a)

/-- The curl of a drag, from its first changes. -/
def curl2 (P : Fin 4 → Fin 4 → ℝ) (i k : Fin 4) : ℝ := P i k - P k i

/-- What still fields are: nothing changes in time, and the second changes do not ask for an order. -/
structure StillG (g₀ : Mat4) (g₁ : Fin 4 → Mat4) (g₂ : Fin 4 → Fin 4 → Mat4) : Prop where
  sym0 : ∀ a b, g₀ a b = g₀ b a
  sym1 : ∀ c a b, g₁ c a b = g₁ c b a
  sym2 : ∀ c d a b, g₂ c d a b = g₂ c d b a
  comm : ∀ c d a b, g₂ c d a b = g₂ d c a b
  time1 : ∀ a b, g₁ 0 a b = 0
  time2 : ∀ d a b, g₂ 0 d a b = 0

structure StillH (P : Fin 4 → Fin 4 → ℝ) (Q : Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop where
  comm : ∀ c d a, Q c d a = Q d c a
  time1 : ∀ a, P 0 a = 0
  time2 : ∀ d a, Q 0 d a = 0

section still
variable {g₀ : Mat4} {g₁ : Fin 4 → Mat4} {g₂ : Fin 4 → Fin 4 → Mat4} {A : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ} {Q : Fin 4 → Fin 4 → Fin 4 → ℝ}

theorem eta_conj (M : Mat4) (k l : Fin 4) : (eta 4 * M * eta 4) k l = (if k = 0 then -1 else 1) * M k l * (if l = 0 then -1 else 1) := by
  rw [eta, Matrix.mul_diagonal, Matrix.diagonal_mul]

set_option maxHeartbeats 1600000 in
/-- **In the directions of space the two drags bend space by their product, and by their curls.** -/
theorem still_space (G : StillG g₀ g₁ g₂) (H : StillH P Q) (dg : ∀ j, j ≠ 0 → (g₂ 1 j 0 1 - g₂ 1 1 0 j) + (g₂ 2 j 0 2 - g₂ 2 2 0 j) + (g₂ 3 j 0 3 - g₂ 3 3 0 j) = 0) (dh : ∀ j, j ≠ 0 → (Q 1 j 1 - Q 1 1 j) + (Q 2 j 2 - Q 2 2 j) + (Q 3 j 3 - Q 3 3 j) = 0)
    {k j : Fin 4} (hk : k ≠ 0) (hj : j ≠ 0) :
    bil g₀ g₁ g₂ (offM A) (fun c => offM (P c)) (fun c d => offM (Q c d)) k j = ricSum (prodD g₀ g₁ g₂ A P Q) k j +
      1 / 2 * ((curl2 (fun c a => g₁ c 0 a) k 1 * curl2 P j 1 + curl2 P k 1 * curl2 (fun c a => g₁ c 0 a) j 1) + (curl2 (fun c a => g₁ c 0 a) k 2 * curl2 P j 2 + curl2 P k 2 * curl2 (fun c a => g₁ c 0 a) j 2) +
        (curl2 (fun c a => g₁ c 0 a) k 3 * curl2 P j 3 + curl2 P k 3 * curl2 (fun c a => g₁ c 0 a) j 3)) := by
  have t2 : ∀ d a b, g₂ d 0 a b = 0 := fun d a b => by rw [G.comm, G.time2]
  have q2 : ∀ d a, Q d 0 a = 0 := fun d a => by rw [H.comm, H.time2]
  have g1 := dg 1 (by decide); have g2 := dg 2 (by decide); have g3 := dg 3 (by decide)
  have h1 := dh 1 (by decide); have h2 := dh 2 (by decide); have h3 := dh 3 (by decide)
  simp only [bil, midB, syB, low1, eta_conj]
  fin_cases k <;> fin_cases j <;> first | exact absurd rfl hk | exact absurd rfl hj | skip
  all_goals
    simp [Fin.sum_univ_four, eta, Matrix.diagonal_apply, offM, ricSum, prodD, curl2, G.time1, G.time2, t2, H.time1, H.time2, q2, G.sym0 1 0, G.sym0 2 0, G.sym0 3 0, G.sym1 _ 1 0, G.sym1 _ 2 0, G.sym1 _ 3 0, G.sym2 _ _ 1 0, G.sym2 _ _ 2 0, G.sym2 _ _ 3 0]
    simp only [G.comm 2 1, G.comm 3 1, G.comm 3 2, H.comm 2 1, H.comm 3 1, H.comm 3 2] at g1 g2 g3 h1 h2 h3 ⊢
  · first | linear_combination (-(1 / 2)) * (g₀ 0 1 * h1 + g₀ 0 1 * h1 + A 1 * g1 + A 1 * g1) | linear_combination (-1) * (g₀ 0 1 * h1 + g₀ 0 1 * h1 + A 1 * g1 + A 1 * g1)
  · first | linear_combination (-(1 / 2)) * (g₀ 0 1 * h2 + g₀ 0 2 * h1 + A 1 * g2 + A 2 * g1) | linear_combination (-1) * (g₀ 0 1 * h2 + g₀ 0 2 * h1 + A 1 * g2 + A 2 * g1)
  · first | linear_combination (-(1 / 2)) * (g₀ 0 1 * h3 + g₀ 0 3 * h1 + A 1 * g3 + A 3 * g1) | linear_combination (-1) * (g₀ 0 1 * h3 + g₀ 0 3 * h1 + A 1 * g3 + A 3 * g1)
  · first | linear_combination (-(1 / 2)) * (g₀ 0 2 * h1 + g₀ 0 1 * h2 + A 2 * g1 + A 1 * g2) | linear_combination (-1) * (g₀ 0 2 * h1 + g₀ 0 1 * h2 + A 2 * g1 + A 1 * g2)
  · first | linear_combination (-(1 / 2)) * (g₀ 0 2 * h2 + g₀ 0 2 * h2 + A 2 * g2 + A 2 * g2) | linear_combination (-1) * (g₀ 0 2 * h2 + g₀ 0 2 * h2 + A 2 * g2 + A 2 * g2)
  · first | linear_combination (-(1 / 2)) * (g₀ 0 2 * h3 + g₀ 0 3 * h2 + A 2 * g3 + A 3 * g2) | linear_combination (-1) * (g₀ 0 2 * h3 + g₀ 0 3 * h2 + A 2 * g3 + A 3 * g2)
  · first | linear_combination (-(1 / 2)) * (g₀ 0 3 * h1 + g₀ 0 1 * h3 + A 3 * g1 + A 1 * g3) | linear_combination (-1) * (g₀ 0 3 * h1 + g₀ 0 1 * h3 + A 3 * g1 + A 1 * g3)
  · first | linear_combination (-(1 / 2)) * (g₀ 0 3 * h2 + g₀ 0 2 * h3 + A 3 * g2 + A 2 * g3) | linear_combination (-1) * (g₀ 0 3 * h2 + g₀ 0 2 * h3 + A 3 * g2 + A 2 * g3)
  · first | linear_combination (-(1 / 2)) * (g₀ 0 3 * h3 + g₀ 0 3 * h3 + A 3 * g3 + A 3 * g3) | linear_combination (-1) * (g₀ 0 3 * h3 + g₀ 0 3 * h3 + A 3 * g3 + A 3 * g3)

/-- **In the direction of time**, by their curls alone. -/
theorem still_time (G : StillG g₀ g₁ g₂) (H : StillH P Q) :
    bil g₀ g₁ g₂ (offM A) (fun c => offM (P c)) (fun c d => offM (Q c d)) 0 0 = curl2 (fun c a => g₁ c 0 a) 1 2 * curl2 P 1 2 + curl2 (fun c a => g₁ c 0 a) 1 3 * curl2 P 1 3 + curl2 (fun c a => g₁ c 0 a) 2 3 * curl2 P 2 3 ∧ ricSum (prodD g₀ g₁ g₂ A P Q) 0 0 = 0 := by
  have t2 : ∀ d a b, g₂ d 0 a b = 0 := fun d a b => by rw [G.comm, G.time2]
  have q2 : ∀ d a, Q d 0 a = 0 := fun d a => by rw [H.comm, H.time2]
  constructor
  · simp only [bil, midB, syB, low1, eta_conj]
    simp [Fin.sum_univ_four, eta, Matrix.diagonal_apply, offM, curl2, G.time1, G.time2, t2, H.time1, H.time2, q2, G.sym0 1 0, G.sym0 2 0, G.sym0 3 0, G.sym1 _ 1 0, G.sym1 _ 2 0, G.sym1 _ 3 0, G.sym2 _ _ 1 0, G.sym2 _ _ 2 0, G.sym2 _ _ 3 0]
    ring
  · simp [ricSum, prodD, Fin.sum_univ_four, eta, Matrix.diagonal_apply, t2, q2, G.time1, G.time2, H.time1, H.time2]
end still

end RH.PairWaves

end

#print axioms RH.PairWaves.still_space
#print axioms RH.PairWaves.still_time
