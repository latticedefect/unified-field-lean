import Vendor.Whole.Jan01.TorsionForms.Exists

/-!
# Cartan's law is Cartan's second equation

`cartanPlane` is a law on three directions; `cartanL` (`Connection.lean`) is the left side of Cartan's second equation as it is used for the spinning universe (`spin_bounce`).

* **`cartanPlane_table`**: the table of the first is `−12` times the second: `T^d_{ab} + δ^d_b T_a − δ^d_a T_b`.

So the equation whose source is the spin in `Bounce.lean` is the law that has to be zero in `einstein_cartan_empty`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.CascadeBoxes RH.FromSymmetry

theorem vol4_swap12 (u v w z : Vec4) : vol4 u w v z = -vol4 u v w z := by
  have := (Matrix.detRowAlternating (n := Fin 4) (R := ℝ)).map_swap ![u, v, w, z] (show (1 : Fin 4) ≠ 2 by decide)
  unfold vol4; rw [← this]; congr 1; funext i; fin_cases i <;> rfl

theorem volN_vol4 (d : Fin 4) (r : Fin 3 → Fin 4) : volN d r = vol4 (ax d) (ax (r 0)) (ax (r 1)) (ax (r 2)) := by
  show Matrix.det _ = Matrix.det (Matrix.of ![ax d, ax (r 0), ax (r 1), ax (r 2)] : Mat 4)
  congr 1; ext i j; fin_cases i <;> rfl

/-- Two volumes with one direction shared. -/
theorem shared (d j k a b c : Fin 4) : ∑ h, vol4 (ax d) (ax h) (ax j) (ax k) * vol4 (ax a) (ax b) (ax h) (ax c) = -gd ![d, j, k] ![a, b, c] := by
  have e : ∀ h : Fin 4, vol4 (ax d) (ax h) (ax j) (ax k) * vol4 (ax a) (ax b) (ax h) (ax c) = -(if h ∈ univ.image (![d, j, k] : Fin 3 → Fin 4) then 0 else gdet (![d, j, k] : Fin 3 → Fin 4) ![a, b, c]) := fun h => by
    rw [← gdet_step, ← gdet_equiv (finSuccEquiv 3), vol4_swap (ax h) (ax d), vol4_swap12 (ax a) (ax h) (ax b), vol4_swap (ax h) (ax a), neg_neg, neg_mul]
    congr 1
    have := volN_mul (m := 3) h h ![d, j, k] ![a, b, c]
    rw [volN_vol4, volN_vol4] at this
    refine this.trans ?_
    congr 1 <;> (funext i; refine Fin.cases ?_ (fun i => ?_) i) <;> simp
  simp only [e, sum_neg_distrib]
  congr 1
  show _ = gdet (![d, j, k] : Fin 3 → Fin 4) ![a, b, c]
  by_cases hi : Function.Injective (![d, j, k] : Fin 3 → Fin 4)
  · rw [sum_ite, sum_const_zero, zero_add, sum_const, filter_not, card_sdiff_of_subset (filter_subset _ _), card_univ, Fintype.card_fin,
      show (univ.filter fun i => i ∈ univ.image (![d, j, k] : Fin 3 → Fin 4)) = univ.image (![d, j, k] : Fin 3 → Fin 4) by ext; simp, card_image_of_injective _ hi, card_univ, Fintype.card_fin]
    simp
  · rw [gdet_not_inj _ hi]; simp

/-- **Cartan's law is Cartan's second equation.** -/
theorem cartanPlane_table {T : Tor} (hT : ∀ c i j, T c i j = -T c j i) (d a b : Fin 4) : ∑ r : Fin 3 → Fin 4, volN d r * OnAxes (cartanPlane a b) T r = -12 * cartanL T d a b := by
  -- the sum over the orders is six times one order
  have each : ∀ σ : Equiv.Perm (Fin 3), ∑ r : Fin 3 → Fin 4, volN d r * (((Equiv.Perm.sign σ : ℤ) : ℝ) * ecRead a b (fun i => ax (r (σ i))) fun i j => torAx T r (σ i) (σ j)) = ∑ r : Fin 3 → Fin 4, volN d r * ecRead a b (fun i => ax (r i)) (torAx T r) := fun σ => by
    rw [← (Equiv.arrowCongr σ (Equiv.refl (Fin 4))).symm.sum_comp (fun r : Fin 3 → Fin 4 => volN d r * ecRead a b (fun i => ax (r i)) (torAx T r))]
    refine sum_congr rfl fun r _ => ?_
    have e : (Equiv.arrowCongr σ (Equiv.refl (Fin 4))).symm r = r ∘ σ := rfl
    rw [e, volN_perm, mul_comm (((Equiv.Perm.sign σ : ℤ) : ℝ)) (volN d r), mul_assoc]; rfl
  have six : ∑ r : Fin 3 → Fin 4, volN d r * OnAxes (cartanPlane a b) T r = 6 * ∑ r : Fin 3 → Fin 4, volN d r * ecRead a b (fun i => ax (r i)) (torAx T r) := by
    simp only [OnAxes, cartanPlane, alt, mul_sum (s := (univ : Finset (Equiv.Perm (Fin 3))))]
    rw [sum_comm]; simp only [each, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Nat.factorial]
  have lin : ∀ h j k : Fin 4, vol4 (ax a) (ax b) (ax h) (fun c => T c j k) = ∑ c, T c j k * vol4 (ax a) (ax b) (ax h) (ax c) := fun h j k => by
    have u : ∀ u : Vec4, vol4 (ax a) (ax b) (ax h) u = (Matrix.detRowAlternating (n := Fin 4) (R := ℝ)).toMultilinearMap.toLinearMap ![ax a, ax b, ax h, 0] 3 u := fun u => by unfold vol4; rw [upd3 (ax a) (ax b) (ax h) u]; rfl
    have e : (fun c => T c j k) = ∑ c, T c j k • (ax c : Vec4) := by funext x; simp [ax]
    rw [e, u, map_sum]; exact sum_congr rfl fun p _ => by rw [map_smul, ← u, smul_eq_mul]
  rw [six, sum_congr rfl fun r _ => show volN d r * ecRead a b (fun i => ax (r i)) (torAx T r) = vol4 (ax d) (ax (r 0)) (ax (r 1)) (ax (r 2)) * vol4 (ax a) (ax b) (ax (r 0)) (fun c => T c (r 1) (r 2)) by rw [volN_vol4]; rfl,
    sum_three fun h j k => vol4 (ax d) (ax h) (ax j) (ax k) * vol4 (ax a) (ax b) (ax h) (fun c => T c j k)]
  have g : ∑ h, ∑ j, ∑ k, vol4 (ax d) (ax h) (ax j) (ax k) * vol4 (ax a) (ax b) (ax h) (fun c => T c j k) = -∑ j, ∑ k, ∑ c, T c j k * gd ![d, j, k] ![a, b, c] := by
    rw [sum_comm, ← sum_neg_distrib]; refine sum_congr rfl fun j _ => ?_
    rw [sum_comm, ← sum_neg_distrib]; refine sum_congr rfl fun k _ => ?_
    simp only [lin, mul_sum]
    rw [sum_comm, ← sum_neg_distrib]; refine sum_congr rfl fun c _ => ?_
    rw [← mul_neg, ← shared, mul_sum]; exact sum_congr rfl fun h _ => by ring
  have gg : ∀ j k c : Fin 4, gd ![d, j, k] ![a, b, c] = dl d a * (dl j b * dl k c) - dl d a * (dl j c * dl k b) - dl d b * (dl j a * dl k c) + dl d b * (dl j c * dl k a) + dl d c * (dl j a * dl k b) - dl d c * (dl j b * dl k a) := fun j k c => by
    rw [gd, Matrix.det_fin_three]; simp only [Matrix.of_apply, Matrix.cons_val]; ring
  rw [g]
  simp only [gg, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  simp only [dl, mul_ite, mul_zero, mul_one, sum_ite_eq, sum_ite_eq', mem_univ, if_true, sum_ite_irrel, sum_const_zero]
  have s1 : ∀ b, ∑ x, T x b x = -tr1 T b := fun b => by rw [tr1, ← sum_neg_distrib]; exact sum_congr rfl fun c _ => hT c b c
  simp only [s1, show ∀ b, ∑ x, T x x b = tr1 T b from fun _ => rfl, cartanL, hT d b a]
  split_ifs <;> ring

end RH.TorsionForms
