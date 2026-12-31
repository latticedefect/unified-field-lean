import Vendor.Whole.Dec30.ThesisDirac.WaysEinstein

/-!
# Einstein's equation from light: what every ray sees, and a load that is kept

Tom, 2026-12-30: "please eserach rigoursly for things to join onto , everywhr and broadly".

In plain words:  if along every ray of light the bending is the load, and the load is kept, then gravity is Einstein's, with one constant for all of space.
Shape:           changes that add up to zero: the load is kept, so the number that light cannot see has to be the same everywhere.
Searched:        @photon @heat @horizon, `ricci_on_null`, `Raychaudhuri`, `Jacobson`, `null`, `light cone`, `IsLorentzianAt`, `k ⬝ᵥ S *ᵥ k = 0`.
Same as:         `Dec25/PenroseFocusing/RicciFocus.lean:173` `ricci_on_null`: in a vacuum with a constant the Ricci tensor is zero on light. That is one direction, for `T = 0`; the other direction is new here.
                 `Dec30/ThesisDirac/WaysEinstein.lean` `einstein_iff`: the same with the 24 ways of each point and a number put in for each. Light has `g(k, k) = 0`, so no number is needed.
                 `Dec25/PenroseFocusing/Focusing.lean:83` `penrose_focusing`: `Ric(k, k)` is what focuses a bundle of rays.

* **`light_flat`**, **`light_point`**: a symmetric tensor that is zero on all light rays of a point is a number times the metric there, in every dimension.
* **`einstein_from_light`**: on a connected open part of space-time, for `κ ≠ 0`: `Ric(k, k) = κ T(k, k)` on every ray of every point and `∇·T = 0`, exactly if `G + Λ g = κ T` with one constant `Λ`.
* **`half_are_light`**: with the sign of time turned, the 12 ways that go in time are rays of light on the lattice.

**What it teaches.** `einstein_iff` had one thing put in, the number `l` with `g(v, v)` at every point. Light takes it away: it does not see it. What light cannot see is Einstein's constant, and it is one constant only because the load is kept. On the lattice the part `⅓ R g(v, v)` drops out on the 12 ways of light for the same reason.

**Triviality check.** `light_flat` tests three rays, `(1, ±1)` and `(1, 3/5, 4/5)`. The argument is known: it is the last step of Jacobson's derivation from the heat of every local horizon (1995), who gets the first condition from `δQ = T δS`. That step, from heat to `Ric(k, k)`, is not here.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.Identities
attribute [-instance] Classical.decEq Classical.propDecidable

variable {n : ℕ}

/-! ## Light at one point -/

/-- The form of a matrix on two vectors. -/
def form (S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ) : ℝ := a ⬝ᵥ (S *ᵥ b)

theorem form_add_left (S : Matrix (Fin n) (Fin n) ℝ) (a b c : Fin n → ℝ) : form S (a + b) c = form S a c + form S b c := by simp [form]
theorem form_add_right (S : Matrix (Fin n) (Fin n) ℝ) (a b c : Fin n → ℝ) : form S a (b + c) = form S a b + form S a c := by simp [form, mulVec_add]
theorem form_smul_left (S : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (a b : Fin n → ℝ) : form S (t • a) b = t * form S a b := by simp [form]
theorem form_smul_right (S : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (a b : Fin n → ℝ) : form S a (t • b) = t * form S a b := by simp [form, mulVec_smul]
theorem form_single (S : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) : form S (Pi.single i 1) (Pi.single j 1) = S i j := by simp [form]
theorem form_symm {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (a b : Fin n → ℝ) : form S a b = form S b a := by
  rw [form, form, dotProduct_mulVec, ← mulVec_transpose, hS.eq, dotProduct_comm]

/-- **What light does not see is a multiple of the metric**, for the metric of special relativity: if a symmetric tensor is zero on every light ray, `S(k, k) = 0` for all `k` with `−k₀² + Σ kᵢ² = 0`, it is a number times that metric. -/
theorem light_flat {i₀ : Fin n} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (h : ∀ k, form (diagonal fun i => if i = i₀ then (-1 : ℝ) else 1) k k = 0 → form S k k = 0) :
    S = (-S i₀ i₀) • diagonal fun i => if i = i₀ then (-1 : ℝ) else 1 := by
  set D : Matrix (Fin n) (Fin n) ℝ := diagonal fun i => if i = i₀ then (-1 : ℝ) else 1 with hD
  have Ds : D.IsSymm := isSymm_diagonal _
  have d : ∀ i j, D i j = if i = j then (if i = i₀ then -1 else 1) else 0 := fun i j => by rw [hD, diagonal_apply]
  have two : ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm → ∀ (s : ℝ) i, form M (Pi.single i₀ 1 + s • Pi.single i 1) (Pi.single i₀ 1 + s • Pi.single i 1) = M i₀ i₀ + 2 * s * M i₀ i + s ^ 2 * M i i := fun M hM s i => by
    simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, form_single]; rw [hM.apply i₀ i]; ring
  have off : ∀ i, i ≠ i₀ → S i₀ i = 0 ∧ S i i = -S i₀ i₀ := fun i hi => by
    have p := h _ (by rw [two D Ds 1 i, d, d, d, if_pos rfl, if_pos rfl, if_neg (Ne.symm hi), if_pos rfl, if_neg hi]; norm_num)
    have m := h _ (by rw [two D Ds (-1) i, d, d, d, if_pos rfl, if_pos rfl, if_neg (Ne.symm hi), if_pos rfl, if_neg hi]; norm_num)
    rw [two S hS] at p m; constructor <;> linarith
  have cross : ∀ i j, i ≠ i₀ → j ≠ i₀ → i ≠ j → S i j = 0 := fun i j hi hj hij => by
    have three : ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm → form M (Pi.single i₀ (1 : ℝ) + (3 / 5 : ℝ) • Pi.single i 1 + (4 / 5 : ℝ) • Pi.single j 1) (Pi.single i₀ (1 : ℝ) + (3 / 5 : ℝ) • Pi.single i 1 + (4 / 5 : ℝ) • Pi.single j 1) = M i₀ i₀ + 9 / 25 * M i i + 16 / 25 * M j j + 6 / 5 * M i₀ i + 8 / 5 * M i₀ j + 24 / 25 * M i j := fun M hM => by
      simp only [form_add_left, form_add_right, form_smul_left, form_smul_right, form_single]; rw [hM.apply i₀ i, hM.apply i₀ j, hM.apply i j]; ring
    have z := h _ (by rw [three D Ds]; simp only [d, if_true, hi, hj, hij, Ne.symm hi, Ne.symm hj, if_false]; norm_num)
    rw [three S hS, (off i hi).1, (off j hj).1, (off i hi).2, (off j hj).2] at z; linarith
  ext i j
  rw [Matrix.smul_apply, d, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl]; by_cases hi : i = i₀
    · subst hi; rw [if_pos rfl]; ring
    · rw [if_neg hi, (off i hi).2]; ring
  · rw [if_neg hij, mul_zero]
    by_cases hi : i = i₀
    · subst hi; exact (off j (Ne.symm hij)).1
    · by_cases hj : j = i₀
      · subst hj; rw [← hS.apply]; exact (off i hi).1
      · exact cross i j hi hj hij

/-- **The same for every metric of the kind of space-time**: a symmetric tensor that is zero on all light rays of a point is a number times the metric there. -/
theorem light_point {g : MetricField n} {p : Coord n} (hL : IsLorentzianAt g p) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.IsSymm) (h : ∀ k, form (g p) k k = 0 → form S k k = 0) : ∃ l : ℝ, S = l • g p := by
  obtain ⟨-, P, i₀, hP, e⟩ := hL
  have pull : ∀ (M : Matrix (Fin n) (Fin n) ℝ) k, form (Pᵀ * M * P) k k = form M (P *ᵥ k) (P *ᵥ k) := fun M k => by
    rw [form, form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have f := light_flat (i₀ := i₀) (S := Pᵀ * S * P) (by rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hS.eq, Matrix.mul_assoc]) fun k hk => by
    rw [pull]; refine h _ ?_; rw [← pull, e]; exact hk
  refine ⟨-(Pᵀ * S * P) i₀ i₀, ?_⟩
  set l := -(Pᵀ * S * P) i₀ i₀ with hl
  rw [← e] at f
  have u : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).2 hP
  have ut : IsUnit Pᵀ := (Matrix.isUnit_iff_isUnit_det _).2 (by rwa [det_transpose])
  have k : Pᵀ * S * P = Pᵀ * (l • g p) * P := by rw [f]; simp [Matrix.mul_smul, Matrix.smul_mul]
  exact ut.mul_left_cancel (u.mul_right_cancel k)

/-! ## Einstein's equation from light -/

variable {g T : MetricField 4} {V : Set (Coord 4)} {κ : ℝ}

theorem form_eq_quad (S : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℤ) : form S (fun i => (v i : ℝ)) (fun i => (v i : ℝ)) = RH.ThesisDirac.quad S v := by
  simp only [form, dotProduct, mulVec, Finset.mul_sum, RH.ThesisDirac.quad]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Light and a load that is kept give Einstein's equation, and nothing else does.** On a connected open part of space-time, for `κ ≠ 0`: along every light ray of every point `Ric(k, k) = κ T(k, k)`, and `∇·T = 0`, exactly if `G + Λ g = κ T` with one constant `Λ`. No number is put in at any point. -/
theorem einstein_from_light (hV : IsOpen V) (hc : IsPreconnected V) (hg : IsMetricOn g V) (h3 : ∀ q ∈ V, SmoothM 3 g q) (hL : ∀ q ∈ V, IsLorentzianAt g q) (hT : ∀ q ∈ V, DiffM T q) (hTs : ∀ q ∈ V, (T q).IsSymm) (hκ : κ ≠ 0) :
    ((∀ q ∈ V, ∀ j, covDiv g T j q = 0) ∧ ∀ q ∈ V, ∀ k, form (g q) k k = 0 → form (ricM g q) k k = κ * form (T q) k k) ↔ ∃ Λ : ℝ, EinsteinEquation g Λ κ T V := by
  rw [← RH.ThesisDirac.einstein_iff hV hc hg h3 hT hTs hκ]
  have sub : ∀ q k, form (ricM g q - κ • T q) k k = form (ricM g q) k k - κ * form (T q) k k := fun q k => by simp [form, sub_mulVec, smul_mulVec]
  have sR : ∀ q ∈ V, (ricM g q - κ • T q).IsSymm := fun q hq => by
    have : (ricM g q).IsSymm := by ext i j; exact ricci_symm hV hg hq j i
    exact this.sub ((hTs q hq).smul κ)
  refine and_congr_right fun _ => forall₂_congr fun q hq => ⟨fun h => ?_, fun ⟨l, h⟩ k hk => ?_⟩
  · obtain ⟨l, e⟩ := light_point (hL q hq) (sR q hq) fun k hk => by rw [sub, h k hk, sub_self]
    refine ⟨l, fun v _ => ?_⟩
    have := congrArg (fun M => form M (fun i => (v i : ℝ)) (fun i => (v i : ℝ))) e
    simp only [sub] at this
    rw [form_eq_quad, form_eq_quad] at this; rw [this, ← form_eq_quad]; simp [form, smul_mulVec]
  · have e := RH.ThesisDirac.ricci_of_rest hV hg hq (hTs q hq) h
    have : ricM g q - κ • T q = l • g q := by rw [e]; abel
    have := congrArg (fun M => form M k k) this
    simp only [sub] at this
    have z : form (l • g q) k k = l * form (g q) k k := by simp [form, smul_mulVec]
    rw [z, hk, mul_zero] at this; linarith

/-! ## Half of the ways are light -/

/-- With the sign of time turned, `−v₀² + v₁² + v₂² + v₃²`, the twelve ways that go in time are light rays of the lattice and the twelve in space are not. -/
theorem half_are_light : (∀ v ∈ RH.ThesisDirac.ways, -v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 0 ↔ v 0 ≠ 0) ∧ (RH.ThesisDirac.ways.filter fun v => v 0 ≠ 0).card = 12 := by constructor <;> decide +kernel

end RH.WaysJoins
