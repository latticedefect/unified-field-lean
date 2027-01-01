import Vendor.Whole.Dec31.CascadeBoxes.OnlyFour

/-!
# Only four, for every response of any order that is a form

Tom, 2026-12-31: "Go after them". `only_four` was for the two first tensors of Lovelock. Emad Mostaque's class (`Derivations/FourDimensions.lean`, `Admissible`) is given by what the left side of an equation of gravity must be: a form on space-time made of the frame and the curvature. What a form does is never use a direction twice. That alone is used here; no symmetry under the turns of the frame is asked.

* `Resp k`: a response of order `k` in the curvature: any coefficients that are zero when one of the `2k + 1` directions they read is used twice. All of Lovelock's tensors are of this kind, and so is every alternating form.
* **`resp_zero`**: of order two or more it is zero in four dimensions or fewer, for every curvature: five directions are needed.
* `lovResp1`, `lovResp2`: Lovelock's first two are such responses.
* **`only_four_all`**: from three dimensions on, with any signs of the metric: empty space can carry a wave, and every equation made of such responses of orders `1` to `N`, for any `N`, whose first one reads constant curvature, has one empty space among those of constant curvature, exactly in four.

**What it is not.** His class has also a response that detects torsion, and a constant of the universe `H`; here the torsion is zero and the empty space is that of `H = 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CascadeBoxes

open Finset

variable {n k : ℕ}

/-- The `2k + 1` directions that a response of order `k` reads. -/
def dirs (a : Fin n) (c c' : Fin k → Fin n) : Option (Fin k ⊕ Fin k) → Fin n := fun o => o.elim a (Sum.elim c c')

/-- **A response of order `k`**: coefficients that never use a direction twice. -/
structure Resp (n k : ℕ) where
  coef : Fin n → (Fin k → Fin n) → (Fin k → Fin n) → Fin n → (Fin k → Fin n) → (Fin k → Fin n) → ℝ
  alt : ∀ a c c' b d d', ¬Function.Injective (dirs a c c') → coef a c c' b d d' = 0

/-- Its value on a curvature. -/
def Resp.val (r : Resp n k) (R : Cu n) (a b : Fin n) : ℝ := ∑ c, ∑ c', ∑ d, ∑ d', r.coef a c c' b d d' * ∏ i, R (c i) (c' i) (d i) (d' i)

/-- **It needs `2k + 1` different directions.** -/
theorem resp_zero (h : n < 2 * k + 1) (r : Resp n k) (R : Cu n) : r.val R = 0 := by
  funext a b
  refine sum_eq_zero fun c _ => sum_eq_zero fun c' _ => sum_eq_zero fun d _ => sum_eq_zero fun d' _ => ?_
  rw [r.alt _ _ _ _ _ _ fun hi => ?_, zero_mul]
  have := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin] at this
  omega

/-- On constant curvature it is a power. -/
theorem resp_const (r : Resp n k) (K : ℝ) (a b : Fin n) : r.val (con K) a b = K ^ k * r.val (con 1) a b := by
  have e : ∀ x y z w : Fin n, (con K : Cu n) x y z w = K * con 1 x y z w := fun x y z w => by simp only [con]; ring
  simp only [Resp.val, e, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => sum_congr rfl fun d _ => sum_congr rfl fun d' _ => ?_
  ring

/-- Two directions as one and one. -/
def split1 : ((Fin 1 → Fin n) × (Fin 1 → Fin n)) ≃ (Fin 2 → Fin n) where
  toFun p := ![p.1 0, p.2 0]
  invFun c := (![c 0], ![c 1])
  left_inv p := by ext i <;> fin_cases i <;> rfl
  right_inv c := by ext i; fin_cases i <;> rfl

/-- Four directions as two and two. -/
def split2 : ((Fin 2 → Fin n) × (Fin 2 → Fin n)) ≃ (Fin 4 → Fin n) where
  toFun p := ![p.1 0, p.2 0, p.1 1, p.2 1]
  invFun c := (![c 0, c 2], ![c 1, c 3])
  left_inv p := by ext i <;> fin_cases i <;> rfl
  right_inv c := by ext i; fin_cases i <;> rfl

/-- **Lovelock's first tensor is a response.** -/
def lovResp1 (n : ℕ) : Resp n 1 where
  coef a c c' b d d' := gd (Matrix.vecCons a (split1 (c, c'))) (Matrix.vecCons b (split1 (d, d')))
  alt a c c' b d d' h := gd_of_not_inj _ fun hi => h (by
    have e : dirs a c c' = Matrix.vecCons a (split1 (c, c')) ∘ fun o : Option (Fin 1 ⊕ Fin 1) => (o.elim 0 (Sum.elim ![1] ![2]) : Fin 3) := by
      funext o; rcases o with _ | i | i
      · rfl
      · fin_cases i; rfl
      · fin_cases i; rfl
    rw [e]; exact hi.comp (by decide))

/-- **And the second.** -/
def lovResp2 (n : ℕ) : Resp n 2 where
  coef a c c' b d d' := gd (Matrix.vecCons a (split2 (c, c'))) (Matrix.vecCons b (split2 (d, d')))
  alt a c c' b d d' h := gd_of_not_inj _ fun hi => h (by
    have e : dirs a c c' = Matrix.vecCons a (split2 (c, c')) ∘ fun o : Option (Fin 2 ⊕ Fin 2) => (o.elim 0 (Sum.elim ![1, 3] ![2, 4]) : Fin 5) := by
      funext o; rcases o with _ | i | i
      · rfl
      · fin_cases i <;> rfl
      · fin_cases i <;> rfl
    rw [e]; exact hi.comp (by decide))

theorem lovResp1_val (R : Cu n) : (lovResp1 n).val R = lov1 R := by
  funext a b
  rw [lov1, ← split1.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
  rw [← split1.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => sum_congr rfl fun d' _ => ?_
  rw [Fin.prod_univ_one]; rfl

theorem lovResp2_val (R : Cu n) : (lovResp2 n).val R = lov2 R := by
  funext a b
  rw [lov2, ← split2.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => sum_congr rfl fun c' _ => ?_
  rw [← split2.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun d _ => sum_congr rfl fun d' _ => ?_
  rw [Fin.prod_univ_two]; rfl

/-- Lovelock's first two, and nothing of higher order. -/
def lovAll (n : ℕ) : ∀ k, Resp n k
  | 1 => lovResp1 n
  | 2 => lovResp2 n
  | _ => ⟨fun _ _ _ _ _ _ => 0, fun _ _ _ _ _ _ _ => rfl⟩

/-- **Only four, for responses of every order.** -/
theorem only_four_all (h3 : 3 ≤ n) {ε : Fin n → ℝ} (hε : ∀ a, ε a * ε a = 1) :
    (Waves ε ∧ ∀ N : ℕ, 1 ≤ N → ∀ r : ∀ k, Resp n k, (∃ a b, (r 1).val (con 1) a b ≠ 0) → ∀ K : ℝ, (∀ a b, ∑ k ∈ Icc 1 N, (r k).val (con K) a b = 0) → K = 0) ↔ n = 4 := by
  constructor
  · rintro ⟨hw, h⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h4 | h4
    · obtain rfl : n = 3 := by omega
      exact no_waves_three hε hw
    · obtain ⟨K, hK, hE⟩ := second_vacuum (n := n) (by omega) one_ne_zero
      refine hK (h 2 (by norm_num) (lovAll n) ?_ K fun a b => ?_)
      · have a0 : Fin n := ⟨0, by omega⟩
        refine ⟨a0, a0, ?_⟩
        show (lovResp1 n).val (con 1) a0 a0 ≠ 0
        rw [lovResp1_val, lov1_const, if_pos rfl]
        have : (0 : ℝ) < ways 2 a0 := Nat.cast_pos.2 (ways_pos (by omega) a0)
        positivity
      · have e : Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
        rw [e, sum_pair (by norm_num)]
        show (lovResp1 n).val (con K) a b + (lovResp2 n).val (con K) a b = 0
        rw [lovResp1_val, lovResp2_val]
        have := hE a b
        rwa [one_mul] at this
  · rintro rfl
    refine ⟨waves_four hε, fun N hN r ⟨a, b, hab⟩ K h => ?_⟩
    have h1 := h a b
    rw [sum_eq_single 1 (fun k hk hk1 => ?_) fun hn => absurd (mem_Icc.2 ⟨le_rfl, hN⟩) hn, resp_const, pow_one] at h1
    · exact (mul_eq_zero.1 h1).resolve_right hab
    · have := (mem_Icc.1 hk).1
      rw [resp_zero (by omega)]; rfl

end RH.CascadeBoxes

#print axioms RH.CascadeBoxes.resp_zero
#print axioms RH.CascadeBoxes.only_four_all
