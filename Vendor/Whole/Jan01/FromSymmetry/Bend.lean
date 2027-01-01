import Vendor.Whole.Jan01.FromSymmetry.FluxEmpty

/-!
# There is such a law

* `bend`: for the direction `a` and three directions, the volume of `a`, one of the three, and the plane that the curvature along the other two turns in, added over the three.
* **`bend_form`**, **`bend_turns`**, **`bend_reads`**: it is a form, it turns with the frame, and it reads the curvature.
* **`bend_empty`**: so it is a law to which `natural_empty` applies.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FromSymmetry

open Finset Matrix RH.CascadeBoxes RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.Identities
attribute [-instance] Classical.decEq Classical.propDecidable

/-- One direction against one turning. -/
def bt (a : Fin 4) (u : V4) (w : Mat 4) : ℝ := ∑ r : Fin 3 → Fin 4, after (ax a) (fun i => ax (r i)) * (u (r 0) * w (r 1) (r 2))

/-- **The bending of three directions, seen from a fourth.** -/
def bend : Flux := fun a x y => ∑ i, bt a (x i) (y i)

/-- A sum over three places is three sums. -/
theorem sum_three (f : Fin 4 → Fin 4 → Fin 4 → ℝ) : ∑ q : Fin 3 → Fin 4, f (q 0) (q 1) (q 2) = ∑ m, ∑ n, ∑ k, f m n k := by
  let e : (Fin 3 → Fin 4) ≃ Fin 4 × Fin 4 × Fin 4 :=
    { toFun := fun q => (q 0, q 1, q 2), invFun := fun t => ![t.1, t.2.1, t.2.2]
      left_inv := fun q => by funext i; fin_cases i <;> rfl
      right_inv := fun t => rfl }
  rw [Fintype.sum_equiv e (fun q => f (q 0) (q 1) (q 2)) (fun t => f t.1 t.2.1 t.2.2) fun q => rfl]
  simp only [Fintype.sum_prod_type]

theorem bt_expand (a : Fin 4) (e : Fin 4 → V4) (Ω : Fin 4 → Fin 4 → Mat 4) (u v w : V4) :
    bt a (∑ m, u m • e m) (along Ω v w) = ∑ q : Fin 3 → Fin 4, bt a (e (q 0)) (Ω (q 1) (q 2)) * (u (q 0) * v (q 1) * w (q 2)) := by
  rw [sum_three fun m n k => bt a (e m) (Ω n k) * (u m * v n * w k)]
  simp only [bt, along, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.smul_apply, sum_mul, mul_sum]
  calc _ = ∑ r : Fin 3 → Fin 4, ∑ m, ∑ n, ∑ k, after (ax a) (fun i => ax (r i)) * (u m * e m (r 0) * (v n * w k * Ω n k (r 1) (r 2))) :=
        sum_congr rfl fun r _ => (sum_congr rfl fun n _ => sum_comm).trans sum_comm
    _ = ∑ m, ∑ r : Fin 3 → Fin 4, ∑ n, ∑ k, after (ax a) (fun i => ax (r i)) * (u m * e m (r 0) * (v n * w k * Ω n k (r 1) (r 2))) := sum_comm
    _ = ∑ m, ∑ n, ∑ r : Fin 3 → Fin 4, ∑ k, after (ax a) (fun i => ax (r i)) * (u m * e m (r 0) * (v n * w k * Ω n k (r 1) (r 2))) := sum_congr rfl fun m _ => sum_comm
    _ = ∑ m, ∑ n, ∑ k, ∑ r : Fin 3 → Fin 4, after (ax a) (fun i => ax (r i)) * (u m * e m (r 0) * (v n * w k * Ω n k (r 1) (r 2))) := sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_comm
    _ = _ := sum_congr rfl fun m _ => sum_congr rfl fun n _ => sum_congr rfl fun k _ => sum_congr rfl fun r _ => by ring

/-- **It is a form.** -/
theorem bend_form : IsForm bend := fun a e Ω h1 _ => by
  let C : (Fin 3 → Fin 4) → V4 [⋀^Fin 3]→ₗ[ℝ] ℝ := fun q => (Matrix.detRowAlternating (n := Fin 3) (R := ℝ)).compLinearMap (LinearMap.funLeft ℝ ℝ q)
  have Ce : ∀ q v, C q v = Matrix.det (Matrix.of fun i j => v i (q j)) := fun q v => rfl
  obtain ⟨b, hb⟩ : ∃ b : (Fin 3 → Fin 4) → ℝ, b = fun q => bt a (e (q 0)) (Ω (q 1) (q 2)) := ⟨_, rfl⟩
  refine ⟨∑ q, (1 / 2 * b q) • C q, fun v => ?_⟩
  have L : bend a (fun i => ∑ m, v i m • e m) (pairs Ω v) = ∑ q, b q * (v 0 (q 0) * v 1 (q 1) * v 2 (q 2)) + ∑ q, b q * (v 1 (q 0) * v 2 (q 1) * v 0 (q 2)) + ∑ q, b q * (v 2 (q 0) * v 0 (q 1) * v 1 (q 2)) := by
    rw [bend, Fin.sum_univ_three, hb]
    exact congrArg₂ _ (congrArg₂ _ (bt_expand a e Ω _ _ _) (bt_expand a e Ω _ _ _)) (bt_expand a e Ω _ _ _)
  -- exchange of the last two places
  have sw : ∀ x y z : V4, ∑ q, b q * (x (q 0) * y (q 1) * z (q 2)) = -∑ q, b q * (x (q 0) * z (q 1) * y (q 2)) := fun x y z => by
    rw [hb]
    rw [sum_three fun m n k => bt a (e m) (Ω n k) * (x m * y n * z k), sum_three fun m n k => bt a (e m) (Ω n k) * (x m * z n * y k), ← sum_neg_distrib]
    refine sum_congr rfl fun m _ => ?_
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    have : bt a (e m) (Ω k n) = -bt a (e m) (Ω n k) := by
      rw [h1 n k]; simp only [bt, Matrix.neg_apply, mul_neg, sum_neg_distrib]
    rw [this]; ring
  rw [L]
  have R : (∑ q, (1 / 2 * b q) • C q) v = ∑ q, (1 / 2 * b q) * C q v := by
    have : ∀ s : Finset (Fin 3 → Fin 4), (∑ q ∈ s, (1 / 2 * b q) • C q) v = ∑ q ∈ s, (1 / 2 * b q) * C q v := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert q s hq ih => rw [sum_insert hq, sum_insert hq, AlternatingMap.add_apply, ih]; rfl
    exact this univ
  have D : ∀ q, (1 / 2 * b q) * C q v = 1 / 2 * (b q * (v 0 (q 0) * v 1 (q 1) * v 2 (q 2))) - 1 / 2 * (b q * (v 0 (q 0) * v 2 (q 1) * v 1 (q 2))) - 1 / 2 * (b q * (v 1 (q 0) * v 0 (q 1) * v 2 (q 2)))
      + 1 / 2 * (b q * (v 1 (q 0) * v 2 (q 1) * v 0 (q 2))) + 1 / 2 * (b q * (v 2 (q 0) * v 0 (q 1) * v 1 (q 2))) - 1 / 2 * (b q * (v 2 (q 0) * v 1 (q 1) * v 0 (q 2))) := fun q => by
    rw [Ce, Matrix.det_fin_three]; simp only [Matrix.of_apply]; ring
  rw [R]
  simp only [D, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  linarith [sw (v 0) (v 1) (v 2), sw (v 1) (v 2) (v 0), sw (v 2) (v 0) (v 1)]

/-- **It turns with the frame**, for every turn that keeps volumes. -/
theorem bend_turns {M : Mat 4} (hd : M.det = 1) : TurnsForm bend M := fun a x y _ => by
  have one : ∀ (u : V4) (w : Mat 4), ∑ b, M b a * bt b (M *ᵥ u) (M * w * Mᵀ) = bt a u w := fun u w => by
    -- the volume of four turned axes
    have vol : ∀ s : Fin 3 → Fin 4, ∑ r : Fin 3 → Fin 4, (∑ b, M b a * after (ax b) (fun i => ax (r i))) * (M (r 0) (s 0) * M (r 1) (s 1) * M (r 2) (s 2)) = after (ax a) (fun i => ax (s i)) := fun s => by
      have e1 : ∀ r : Fin 3 → Fin 4, ∑ b, M b a * after (ax b) (fun i => ax (r i)) = after (Mᵀ a) (fun i => ax (r i)) := fun r => by
        conv_rhs => rw [expand_vec (Mᵀ a)]
        rw [after_sum]; rfl
      have e2 := expand (after (Mᵀ a)) fun i => Mᵀ (s i)
      have e3 : after (Mᵀ a) (fun i => Mᵀ (s i)) = after (ax a) (fun i => ax (s i)) := by
        rw [after_apply, after_apply]
        have : (Matrix.of (Matrix.vecCons (Mᵀ a) fun i => Mᵀ (s i)) : Mat 4) = Matrix.of (Matrix.vecCons (ax a) fun i => ax (s i)) * Mᵀ := by
          ext i j
          rw [Matrix.mul_apply]
          refine Fin.cases ?_ (fun i => ?_) i
          · show M j a = ∑ q, ax a q * M j q
            simp [ax]
          · show M j (s i) = ∑ q, ax (s i) q * M j q
            simp [ax]
        rw [this, det_mul, det_transpose, hd, mul_one]
      rw [← e3, e2]
      refine sum_congr rfl fun r _ => ?_
      rw [e1, Fin.prod_univ_three]; simp only [transpose_apply]; ring
    have l : ∀ r : Fin 3 → Fin 4, (M *ᵥ u) (r 0) * (M * w * Mᵀ) (r 1) (r 2) = ∑ s : Fin 3 → Fin 4, M (r 0) (s 0) * M (r 1) (s 1) * M (r 2) (s 2) * (u (s 0) * w (s 1) (s 2)) := fun r => by
      rw [sum_three fun m n k => M (r 0) m * M (r 1) n * M (r 2) k * (u m * w n k)]
      have q : (M * w * Mᵀ) (r 1) (r 2) = ∑ n, ∑ k, M (r 1) n * w n k * M (r 2) k := by
        rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, transpose_apply, sum_mul]; exact sum_comm
      rw [q, show (M *ᵥ u) (r 0) = ∑ m, M (r 0) m * u m from rfl, sum_mul]
      refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun n _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
    simp only [bt, l]
    calc _ = ∑ r : Fin 3 → Fin 4, (∑ b, M b a * after (ax b) (fun i => ax (r i))) * ∑ s : Fin 3 → Fin 4, M (r 0) (s 0) * M (r 1) (s 1) * M (r 2) (s 2) * (u (s 0) * w (s 1) (s 2)) := by
          simp only [mul_sum univ _ (M _ a)]
          rw [sum_comm]
          refine sum_congr rfl fun r _ => ?_
          rw [sum_mul]; exact sum_congr rfl fun b _ => by ring
      _ = ∑ s : Fin 3 → Fin 4, (∑ r : Fin 3 → Fin 4, (∑ b, M b a * after (ax b) (fun i => ax (r i))) * (M (r 0) (s 0) * M (r 1) (s 1) * M (r 2) (s 2))) * (u (s 0) * w (s 1) (s 2)) := by
          simp only [Finset.mul_sum univ (fun s : Fin 3 → Fin 4 => _), sum_mul univ (fun r : Fin 3 → Fin 4 => _)]
          rw [sum_comm]
          exact sum_congr rfl fun s _ => sum_congr rfl fun r _ => by ring
      _ = _ := sum_congr rfl fun s _ => by rw [vol]
  simp only [bend, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => one _ _

/-- **It reads the curvature**: one bent plane is seen by the two directions outside it. -/
theorem bend_reads {ε : Fin 4 → ℝ} (hε : ∀ a, ε a * ε a = 1) : bend 0 (fun i => ax ((![1, 2, 3] : Fin 3 → Fin 4) i)) (cu ε (S (ax 2) (ax 3)).1 ![1, 2, 3]) = 2 * (ε 2 * ε 3) ∧ 2 * (ε 2 * ε 3) ≠ 0 := by
  have ne : ∀ a, ε a ≠ 0 := fun a e => by have := hε a; rw [e] at this; norm_num at this
  refine ⟨?_, mul_ne_zero two_ne_zero (mul_ne_zero (ne _) (ne _))⟩
  have u : ∀ j k, up ε (S (ax 2) (ax 3)).1 j k = (wd (ax 2) (ax 3) j k : ℝ) • Matrix.of fun b c => ε 2 * ε 3 * (ax 2 b * ax 3 c - ax 3 b * ax 2 c) := fun j k => by
    ext b c
    show ε b * ε c * (wd (ax 2) (ax 3) b c * wd (ax 2) (ax 3) j k) = wd (ax 2) (ax 3) j k * (ε 2 * ε 3 * (ax 2 b * ax 3 c - ax 3 b * ax 2 c))
    have s : ∀ i b : Fin 4, ε b * ax i b = ε i * ax i b := fun i b => by
      simp only [ax]; by_cases h : i = b
      · rw [h]
      · rw [if_neg h, mul_zero, mul_zero]
    have e1 : ε b * ε c * wd (ax 2) (ax 3) b c = ε 2 * ε 3 * (ax 2 b * ax 3 c - ax 3 b * ax 2 c) := by
      simp only [wd]; linear_combination (ε c * ax 3 c) * s 2 b + ε 2 * ax 2 b * s 3 c - (ε c * ax 2 c) * s 3 b - ε 3 * ax 3 b * s 2 c
    linear_combination wd (ax 2) (ax 3) j k * e1
  have w1 : wd (ax (2 : Fin 4)) (ax 3) 2 3 = 1 := by simp [wd, ax]
  have w2 : wd (ax (2 : Fin 4)) (ax 3) 3 1 = 0 := by simp [wd, ax]
  have w3 : wd (ax (2 : Fin 4)) (ax 3) 1 2 = 0 := by simp [wd, ax]
  have z : ∀ u, bt 0 u 0 = 0 := fun u => by simp [bt]
  have v : ∀ b c : Fin 4, ∑ r : Fin 3 → Fin 4, after (ax 0) (fun i => ax (r i)) * (ax 1 (r 0) * (ax b (r 1) * ax c (r 2))) = after (ax 0) ![ax 1, ax b, ax c] := fun b c => by
    rw [expand (after (ax 0)) ![ax 1, ax b, ax c]]
    refine sum_congr rfl fun r _ => ?_
    rw [Fin.prod_univ_three]
    show _ = ax 1 (r 0) * ax b (r 1) * ax c (r 2) * _
    ring
  have d1 : after (ax 0) ![ax 1, ax 2, ax 3] = 1 := by
    rw [after_apply, show (Matrix.of (Matrix.vecCons (ax 0) ![ax 1, ax 2, ax 3]) : Mat 4) = 1 by ext i j; fin_cases i <;> fin_cases j <;> simp [ax], det_one]
  have d2 : after (ax 0) ![ax 1, ax 3, ax 2] = -1 := by
    have h := (after (ax 0)).map_swap ![ax 1, ax 2, ax 3] (show (1 : Fin 3) ≠ 2 by decide)
    rw [d1] at h
    rw [← h]; congr 1; funext i; fin_cases i <;> rfl
  rw [bend, Fin.sum_univ_three]
  show bt 0 (ax 1) (up ε _ 2 3) + bt 0 (ax 2) (up ε _ 3 1) + bt 0 (ax 3) (up ε _ 1 2) = _
  rw [u, u, u, w1, w2, w3, zero_smul, z, z, one_smul, add_zero, add_zero]
  have e : bt 0 (ax 1) (Matrix.of fun b c => ε 2 * ε 3 * (ax 2 b * ax 3 c - ax 3 b * ax 2 c)) = ε 2 * ε 3 * (∑ r : Fin 3 → Fin 4, after (ax 0) (fun i => ax (r i)) * (ax 1 (r 0) * (ax 2 (r 1) * ax 3 (r 2))) - ∑ r : Fin 3 → Fin 4, after (ax 0) (fun i => ax (r i)) * (ax 1 (r 0) * (ax 3 (r 1) * ax 2 (r 2)))) := by
    rw [bt, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun r _ => by simp only [Matrix.of_apply]; ring
  rw [e, v, v, d1, d2]; ring

/-- **The law is there**, and its empty spaces are the Einstein metrics. -/
theorem bend_empty (i₀ : Fin 4) : ∃ c : ℝ, ∀ (g : MetricField 4) (V : Set (Coord 4)) (hV : IsOpen V) (hg : IsMetricOn g V), (∀ p ∈ V, IsLorentzianAt g p) →
    ((∀ p, ∀ hp : p ∈ V, ∀ P : Mat 4, IsUnit P.det → Pᵀ * g p * P = diagonal (lz i₀) → ∀ a (r : Fin 3 → Fin 4), bend a (fun i => ax (r i)) (cu (lz i₀) (pull P (curv hV hg hp)).1 r) = 0) ↔ IsEinstein g c V) :=
  natural_empty i₀ bend_form (fun M hM => bend_turns hM.2.1) ⟨0, ![1, 2, 3], S (ax 2) (ax 3), by
    obtain ⟨h1, h2⟩ := bend_reads (lz_sq i₀)
    rw [h1]
    have : bend 0 (fun i => ax ((![1, 2, 3] : Fin 3 → Fin 4) i)) 0 = 0 := by simp [bend, bt]
    rw [this]; exact h2⟩

end RH.FromSymmetry
