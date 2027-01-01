import Vendor.Whole.Jan01.TorsionForms.Cartan
import Vendor.Whole.Jan01.FromSymmetry.Bend

/-!
# There are such laws

* `cartanPlane`: Cartan's law `ε_{abcd} θ^c ∧ T^d`: the volume of a plane of the frame, one direction, and the step of the other two.
* `bendFrame`: the bending of `FromSymmetry/Bend.lean`, as a law that could read torsion.
* **`laws_exist`**: together they have every property that `cartan_empty` asks for. **`einstein_cartan_empty`**: so for these two, both are zero exactly where there is no torsion and `Ric = c g`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.CascadeBoxes RH.FromSymmetry RH.GravityLaw RH.GravityLaw.Covariance

/-- The volume of four vectors. -/
def vol4 (u v w z : Vec4) : ℝ := Matrix.detRowAlternating (n := Fin 4) (R := ℝ) ![u, v, w, z]

theorem vol4_lin (V : Fin 4 → Vec4) (i : Fin 4) (p q : Vec4) (s t : ℝ) : Matrix.detRowAlternating (n := Fin 4) (R := ℝ) (Function.update V i (s • p + t • q)) =
    s * Matrix.detRowAlternating (n := Fin 4) (R := ℝ) (Function.update V i p) + t * Matrix.detRowAlternating (n := Fin 4) (R := ℝ) (Function.update V i q) := by
  rw [AlternatingMap.map_update_add, AlternatingMap.map_update_smul, AlternatingMap.map_update_smul]; rfl

theorem upd0 (u v w z : Vec4) : ![u, v, w, z] = Function.update (![0, v, w, z] : Fin 4 → Vec4) 0 u := by funext i; fin_cases i <;> rfl
theorem upd1 (u v w z : Vec4) : ![u, v, w, z] = Function.update (![u, 0, w, z] : Fin 4 → Vec4) 1 v := by funext i; fin_cases i <;> rfl
theorem upd2 (u v w z : Vec4) : ![u, v, w, z] = Function.update (![u, v, 0, z] : Fin 4 → Vec4) 2 w := by funext i; fin_cases i <;> rfl
theorem upd3 (u v w z : Vec4) : ![u, v, w, z] = Function.update (![u, v, w, 0] : Fin 4 → Vec4) 3 z := by funext i; fin_cases i <;> rfl

theorem vol4_2 (u v w w' z : Vec4) (s t : ℝ) : vol4 u v (s • w + t • w') z = s * vol4 u v w z + t * vol4 u v w' z := by
  unfold vol4; rw [upd2 u v (s • w + t • w') z, upd2 u v w z, upd2 u v w' z]; exact vol4_lin _ _ _ _ _ _

theorem vol4_3 (u v w z z' : Vec4) (s t : ℝ) : vol4 u v w (s • z + t • z') = s * vol4 u v w z + t * vol4 u v w z' := by
  unfold vol4; rw [upd3 u v w (s • z + t • z'), upd3 u v w z, upd3 u v w z']; exact vol4_lin _ _ _ _ _ _

theorem vol4_sum0 (c v w z : Vec4) : vol4 (∑ p, c p • (ax p : Vec4)) v w z = ∑ p, c p * vol4 (ax p) v w z := by
  have u : ∀ u : Vec4, vol4 u v w z = (Matrix.detRowAlternating (n := Fin 4) (R := ℝ)).toMultilinearMap.toLinearMap ![0, v, w, z] 0 u := fun u => by unfold vol4; rw [upd0 u v w z]; rfl
  rw [u, map_sum]; exact sum_congr rfl fun p _ => by rw [map_smul, ← u, smul_eq_mul]

theorem vol4_sum1 (c v w z : Vec4) : vol4 v (∑ p, c p • (ax p : Vec4)) w z = ∑ p, c p * vol4 v (ax p) w z := by
  have u : ∀ u : Vec4, vol4 v u w z = (Matrix.detRowAlternating (n := Fin 4) (R := ℝ)).toMultilinearMap.toLinearMap ![v, 0, w, z] 1 u := fun u => by unfold vol4; rw [upd1 v u w z]; rfl
  rw [u, map_sum]; exact sum_congr rfl fun p _ => by rw [map_smul, ← u, smul_eq_mul]

theorem vol4_swap (u v w z : Vec4) : vol4 v u w z = -vol4 u v w z := by
  have := (Matrix.detRowAlternating (n := Fin 4) (R := ℝ)).map_swap ![u, v, w, z] (show (0 : Fin 4) ≠ 1 by decide)
  unfold vol4; rw [← this]; congr 1; funext i; fin_cases i <;> rfl

theorem vol4_turn (M : Mat 4) (u v w z : Vec4) : vol4 (M *ᵥ u) (M *ᵥ v) (M *ᵥ w) (M *ᵥ z) = vol4 u v w z * M.det := by
  have : (Matrix.of ![M *ᵥ u, M *ᵥ v, M *ᵥ w, M *ᵥ z] : Mat 4) = Matrix.of ![u, v, w, z] * Mᵀ := by
    have e : ∀ u : Vec4, M *ᵥ u = u ᵥ* Mᵀ := fun u => (vecMul_transpose M u).symm
    simp only [e]; ext i j; fin_cases i <;> rfl
  show Matrix.det (Matrix.of ![M *ᵥ u, M *ᵥ v, M *ᵥ w, M *ᵥ z] : Mat 4) = Matrix.det (Matrix.of ![u, v, w, z] : Mat 4) * _
  rw [this, det_mul, det_transpose]

/-- The volume of a plane of the frame, one direction and the step of the other two. -/
def ecRead (a b : Fin 4) : Reading 3 Vec4 Vec4 := fun x t => vol4 (ax a) (ax b) (x 0) (t 1 2)

/-- **Cartan's law**: `ε_{abcd} θ^c ∧ T^d`. -/
def cartanPlane : PlaneLaw := fun a b x t _ => alt (ecRead a b) x t

theorem ecRead_row (a b : Fin 4) : RowLin (ecRead a b) := fun x t _ i p q u w s r => by
  have n : ∀ u w : Vec4, -(s • u + r • w) = s • (-u) + r • (-w) := fun u w => by rw [smul_neg, smul_neg, neg_add]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  · show vol4 _ _ (s • p + r • q) (t 1 2) = s * vol4 _ _ p (t 1 2) + r * vol4 _ _ q (t 1 2); exact vol4_2 _ _ _ _ _ _ _
  · show vol4 _ _ (x 0) (s • u 2 + r • w 2) = s * vol4 _ _ (x 0) (u 2) + r * vol4 _ _ (x 0) (w 2); exact vol4_3 _ _ _ _ _ _ _
  · show vol4 _ _ (x 0) (-(s • u 1 + r • w 1)) = s * vol4 _ _ (x 0) (-u 1) + r * vol4 _ _ (x 0) (-w 1); rw [n]; exact vol4_3 _ _ _ _ _ _ _

theorem cartanPlane_form (a b : Fin 4) : IsFormT (cartanPlane a b) := fun e Θ _ h1 _ _ => alt_form (ecRead_row a b) e Θ h1

theorem cartanPlane_anti (a b : Fin 4) (x : Fin 3 → Vec4) (t : Fin 3 → Fin 3 → Vec4) (y : Fin 3 → Fin 3 → Mat 4) : cartanPlane b a x t y = -cartanPlane a b x t y := by
  have e : ∀ x t, ecRead b a x t = -ecRead a b x t := fun x t => vol4_swap _ _ _ _
  simp only [cartanPlane, alt, e, mul_neg, sum_neg_distrib]

theorem cartanPlane_turns {M : Mat 4} (hM : M.det = 1) : TurnsP cartanPlane M := fun a b x t _ _ _ _ => by
  have one : ∀ (x : Fin 3 → Vec4) (t : Fin 3 → Fin 3 → Vec4), ∑ p, ∑ q, M p a * M q b * ecRead p q (fun i => M *ᵥ x i) (fun i j => M *ᵥ t i j) = ecRead a b x t := fun x t => by
    have col : ∀ j : Fin 4, M *ᵥ ax j = ∑ p, M p j • (ax p : Vec4) := fun j => by funext p; simp [mulVec, dotProduct, ax]
    have tot := vol4_turn M (ax a) (ax b) (x 0) (t 1 2)
    rw [hM, mul_one, col a, col b, vol4_sum0] at tot
    rw [show ecRead a b x t = vol4 (ax a) (ax b) (x 0) (t 1 2) from rfl, ← tot]
    simp only [vol4_sum1, mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [mul_assoc]; rfl
  simp only [cartanPlane, alt, mul_sum]
  calc _ = ∑ p, ∑ σ : Equiv.Perm (Fin 3), ∑ q, ((Equiv.Perm.sign σ : ℤ) : ℝ) * (M p a * M q b * ecRead p q (fun i => M *ᵥ x (σ i)) fun i j => M *ᵥ t (σ i) (σ j)) := by
        refine sum_congr rfl fun p _ => ?_
        rw [sum_comm]
        exact sum_congr rfl fun σ _ => sum_congr rfl fun q _ => by ring
    _ = ∑ σ : Equiv.Perm (Fin 3), ∑ p, ∑ q, ((Equiv.Perm.sign σ : ℤ) : ℝ) * (M p a * M q b * ecRead p q (fun i => M *ᵥ x (σ i)) fun i j => M *ᵥ t (σ i) (σ j)) := sum_comm
    _ = _ := sum_congr rfl fun σ _ => by
        rw [← one (fun i => x (σ i)) fun i j => t (σ i) (σ j)]; simp only [mul_sum]

/-- One step: round a loop in the first two axes space closes up to a step along the fourth. -/
def oneStep : Tor := fun c i j => if c = 3 then ax 0 i * ax 1 j - ax 0 j * ax 1 i else 0

theorem cartanPlane_reads : OnAxes (cartanPlane 0 1) oneStep ![2, 0, 1] = 2 := by
  have pu : (univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1} := by decide
  have D : ∀ (a : Fin 4) (k : ℝ), vol4 (ax 0) (ax 1) (ax a) (k • (ax 3 : Vec4)) = ax 2 a * k := fun a k => by
    have h1 := vol4_3 (ax 0) (ax 1) (ax a) (ax 3) 0 k 0
    rw [smul_zero, add_zero, zero_mul, add_zero] at h1
    rw [h1]
    have z : ∀ i j : Fin 4, i ≠ j → (![ax 0, ax 1, ax a, ax 3] : Fin 4 → Vec4) i = (![ax 0, ax 1, ax a, ax 3] : Fin 4 → Vec4) j → vol4 (ax 0) (ax 1) (ax a) (ax 3) = 0 := fun i j hij h => AlternatingMap.map_eq_zero_of_eq _ _ h hij
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> simp
    · rw [z 0 2 (by decide) rfl]; simp [ax]
    · rw [z 1 2 (by decide) rfl]; simp [ax]
    · have : vol4 (ax 0) (ax 1) (ax 2) (ax 3) = 1 := by
        show Matrix.det (Matrix.of ![ax 0, ax 1, ax 2, ax 3] : Mat 4) = 1
        rw [show (Matrix.of ![ax 0, ax 1, ax 2, ax 3] : Mat 4) = 1 by ext i j; rw [one_apply]; fin_cases i <;> rfl, det_one]
      rw [this]; simp [ax]
    · rw [z 2 3 (by decide) rfl]; simp [ax]
  have v : ∀ i j k : Fin 3, vol4 (ax 0) (ax 1) (ax ((![2, 0, 1] : Fin 3 → Fin 4) i)) (torAx oneStep ![2, 0, 1] j k) =
      ax 2 ((![2, 0, 1] : Fin 3 → Fin 4) i) * (ax 0 ((![2, 0, 1] : Fin 3 → Fin 4) j) * ax 1 ((![2, 0, 1] : Fin 3 → Fin 4) k) - ax 0 ((![2, 0, 1] : Fin 3 → Fin 4) k) * ax 1 ((![2, 0, 1] : Fin 3 → Fin 4) j)) := fun i j k => by
    rw [← D]; congr 1
    funext c; show (if c = 3 then _ else (0 : ℝ)) = _ * (if 3 = c then 1 else 0)
    by_cases h : c = 3
    · subst h; simp
    · simp [h, Ne.symm h]
  show ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℝ) * vol4 (ax 0) (ax 1) (ax ((![2, 0, 1] : Fin 3 → Fin 4) (σ 0))) (torAx oneStep ![2, 0, 1] (σ 1) (σ 2)) = 2
  simp only [v]
  rw [pu]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  simp [Equiv.swap_apply_def, ax]
  try norm_num

/-- The bending of `FromSymmetry`, as a law that could read torsion. -/
def bendFrame : FrameLaw := fun a x _ y => bend a x ![y 1 2, y 2 0, y 0 1]

/-- **There are such laws**: `bendFrame` and `cartanPlane` have every property that `cartan_empty` asks for. -/
theorem laws_exist (i₀ : Fin 4) : (∀ a, IsFormT (bendFrame a)) ∧ (∀ M ∈ Lorentz i₀, TurnsF bendFrame M) ∧ (∀ a b, IsFormT (cartanPlane a b)) ∧ (∀ M ∈ Lorentz i₀, TurnsP cartanPlane M) ∧ (∀ a b x t y, cartanPlane b a x t y = -cartanPlane a b x t y) ∧
    (∃ a, ∃ r : Fin 3 → Fin 4, ∃ R ∈ Alg 4, bendFrame a (fun i => ax (r i)) 0 (cuN (lz i₀) R r) ≠ bendFrame a (fun i => ax (r i)) 0 0) ∧ ∃ a b r, ∃ T : Tor, (∀ c i j, T c i j = -T c j i) ∧ OnAxes (cartanPlane a b) T r ≠ 0 := by
  refine ⟨fun a e _ Ω _ h2 h3 => bend_form a e Ω h2 h3, fun M hM a x t y _ _ hs => ?_, cartanPlane_form, fun M hM => cartanPlane_turns hM.2.1, cartanPlane_anti, ⟨0, ![1, 2, 3], (S (ax 2) (ax 3)).1, (S (ax 2) (ax 3)).2, ?_⟩, 0, 1, ![2, 0, 1], oneStep, fun c i j => ?_, ?_⟩
  · have := bend_turns hM.2.1 a x ![y 1 2, y 2 0, y 0 1] fun i => by fin_cases i <;> exact hs _ _
    rw [show bendFrame a x t y = bend a x ![y 1 2, y 2 0, y 0 1] from rfl, ← this]
    refine sum_congr rfl fun b _ => ?_
    congr 1
  · obtain ⟨h1, h2⟩ := bend_reads (lz_sq i₀)
    have z : bendFrame 0 (fun i => ax ((![1, 2, 3] : Fin 3 → Fin 4) i)) 0 0 = 0 := by
      have b0 : ∀ u, bt 0 u 0 = 0 := fun u => by simp [bt]
      show bend 0 _ _ = 0
      rw [bend, Fin.sum_univ_three]
      show bt 0 _ 0 + bt 0 _ 0 + bt 0 _ 0 = 0
      rw [b0, b0, b0, add_zero, add_zero]
    rw [z]
    show bend 0 _ (cu (lz i₀) (S (ax 2) (ax 3)).1 ![1, 2, 3]) ≠ 0
    rw [h1]; exact h2
  · simp only [oneStep]; split_ifs <;> ring
  · rw [cartanPlane_reads]; norm_num

/-- **Einstein's and Cartan's equations in empty space**, from those two laws: no torsion, and `Ric = c g`. -/
theorem einstein_cartan_empty (i₀ : Fin 4) : ∃ c : ℝ, ∀ (g : MetricField 4) (V : Set (Coord 4)) (_ : IsOpen V) (_ : IsMetricOn g V), (∀ p ∈ V, IsLorentzianAt g p) → ∀ A : Conn 4, (∀ p ∈ V, Keeps g A p) → (∀ p ∈ V, ∀ i, DiffM (A i) p) →
    (NoSource i₀ bendFrame cartanPlane g A V ↔ (∀ p ∈ V, ∀ i, A i p = gammaM g i p) ∧ IsEinstein g c V) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := laws_exist i₀
  exact cartan_empty i₀ h1 h2 h3 h4 h5 h6 h7

end RH.TorsionForms
