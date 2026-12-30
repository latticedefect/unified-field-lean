import Vendor.Whole.Dec29.FractalFabric.Least
import Vendor.Whole.Dec29.FractalFabric.Axis

/-!
# The flux through the layer is odd

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens".

On the double of a slice of side `L`: a number `u` at each site, that half way round changes sign in the third direction only; and a flux `f` through each face, that is up to whole turns the turn of phases `φ` round the face. In the first direction the phases come back with a half turn on one row of links.

* `box_sum`: a sum of changes over half of a circle is the change over half of the circle.
* **`odd_flux`**: the sum over the sites of the angle of the layer times the flux that ends there is at least `8π²` in size. Half of the block has an odd number of ends.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset Real

/-! ## Whole turns -/

/-- The whole turns. -/
def turns : AddSubgroup ℝ := AddSubgroup.zmultiples (2 * π)

lemma mem_turns {a : ℝ} : a ∈ turns ↔ ∃ n : ℤ, a = n * (2 * π) := by
  unfold turns
  rw [AddSubgroup.mem_zmultiples_iff]
  exact exists_congr fun n => by rw [zsmul_eq_mul, eq_comm]

/-- The turn of phases round a face. -/
def rnd {T : Type*} [AddCommGroup T] (s : Fin 3 → T) (φ : T → Fin 3 → ℝ) (i j : Fin 3) (x : T) : ℝ := φ x i + φ (x + s i) j - φ x j - φ (x + s j) i

/-- The flux that ends in the cube at a site. -/
def ends {T : Type*} [AddCommGroup T] (s : Fin 3 → T) (f : Fin 3 → Fin 3 → T → ℝ) (x : T) : ℝ := (f 0 1 (x + s 2) - f 0 1 x) - (f 0 2 (x + s 1) - f 0 2 x) + (f 1 2 (x + s 0) - f 1 2 x)

lemma ends_rnd {T : Type*} [AddCommGroup T] (s : Fin 3 → T) (φ : T → Fin 3 → ℝ) (x : T) : ends s (rnd s φ) x = 0 := by
  unfold ends rnd
  rw [show x + s 1 + s 0 = x + s 0 + s 1 by abel, show x + s 2 + s 0 = x + s 0 + s 2 by abel, show x + s 2 + s 1 = x + s 1 + s 2 by abel]
  ring

/-! ## The slice -/

/-- One step in a slice. -/
def st3 (M : ℕ) (k : Fin 3) : Fin 3 → ZMod M := Pi.single k 1

lemma nst3 {M : ℕ} (n : ℕ) (i k : Fin 3) : (n • st3 M i) k = if k = i then (n : ZMod M) else 0 := by
  unfold st3
  by_cases h : k = i
  · subst h; simp
  · simp [h]

lemma st3_ne {M : ℕ} {i k : Fin 3} (h : k ≠ i) (x : Fin 3 → ZMod M) : (x + st3 M i) k = x k := by simp [st3, h]
lemma st3_self {M : ℕ} (k : Fin 3) (x : Fin 3 → ZMod M) : (x + st3 M k) k = x k + 1 := by simp [st3]
lemma n3_ne {M : ℕ} (n : ℕ) {i k : Fin 3} (h : k ≠ i) (x : Fin 3 → ZMod M) : (x + n • st3 M i) k = x k := by rw [Pi.add_apply, nst3, if_neg h, add_zero]
lemma n3_self {M : ℕ} (n : ℕ) (k : Fin 3) (x : Fin 3 → ZMod M) : (x + n • st3 M k) k = x k + (n : ZMod M) := by rw [Pi.add_apply, nst3, if_pos rfl]

variable {L : ℕ} [NeZero L]

/-- In the first half of the circle. -/
def fh (z : ZMod (2 * L)) : ℝ := if z.val < L then 1 else 0

lemma fh_half (z : ZMod (2 * L)) : fh z + fh (z + (L : ZMod (2 * L))) = 1 := by
  have hv := ZMod.val_lt z
  unfold fh
  rw [val_half (NeZero.pos L)]
  by_cases h : z.val < L
  · simp [h]
  · simp [h]; omega

lemma fh_step (z : ZMod (2 * L)) : fh (z - 1) - fh z = (if z = (L : ZMod (2 * L)) then 1 else 0) - (if z = 0 then 1 else 0) := by
  have hL := NeZero.pos L
  have hv := ZMod.val_lt z
  have hzL : z = (L : ZMod (2 * L)) ↔ z.val = L := by
    constructor
    · intro h; rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    · intro h; conv_lhs => rw [← ZMod.natCast_zmod_val z, h]
  by_cases h0 : z = 0
  · subst h0
    have h1 : (0 - 1 : ZMod (2 * L)) = ((2 * L - 1 : ℕ) : ZMod (2 * L)) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
    have h2 : ¬ (0 : ZMod (2 * L)) = (L : ZMod (2 * L)) := fun h => by rw [hzL, ZMod.val_zero] at h; omega
    unfold fh
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), if_neg (by omega), if_pos (by rw [ZMod.val_zero]; exact hL), if_neg h2, if_pos rfl]
  · have hp : 0 < z.val := Nat.pos_of_ne_zero fun h => h0 ((ZMod.val_eq_zero z).1 h)
    have h1 : z - 1 = ((z.val - 1 : ℕ) : ZMod (2 * L)) := by rw [Nat.cast_sub hp, ZMod.natCast_zmod_val]; simp
    unfold fh
    rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), if_neg h0]
    simp only [hzL]
    split_ifs <;> first | omega | norm_num

/-- **A sum of changes over half a circle is the change over half the circle.** -/
lemma box_sum (k : Fin 3) {V h : (Fin 3 → ZMod (2 * L)) → ℝ} (hV : ∀ x, V (x + st3 (2 * L) k) = V x) :
    ∑ x, fh (x k) * V x * (h (x + st3 (2 * L) k) - h x) = ∑ x, (if x k = 0 then V x * (h (x + L • st3 (2 * L) k) - h x) else 0) := by
  have hVn : ∀ n : ℕ, ∀ x, V (x + n • st3 (2 * L) k) = V x := fun n => by
    induction n with
    | zero => intro x; simp
    | succ n ih => intro x; rw [succ_nsmul, ← add_assoc, hV, ih]
  have e1 : ∑ x, fh (x k) * V x * h (x + st3 (2 * L) k) = ∑ x, fh (x k - 1) * V x * h x := by
    rw [← shift_sum (fun x => fh (x k - 1) * V x * h x) (st3 (2 * L) k)]
    refine sum_congr rfl fun x _ => ?_
    simp only [st3_self, add_sub_cancel_right, hV]
  have e2 : ∑ x, (if x k = (L : ZMod (2 * L)) then V x * h x else 0) = ∑ x, (if x k = 0 then V x * h (x + L • st3 (2 * L) k) else 0) := by
    rw [← shift_sum (fun x => if x k = (L : ZMod (2 * L)) then V x * h x else 0) (L • st3 (2 * L) k)]
    refine sum_congr rfl fun x _ => ?_
    simp only [n3_self, hVn, add_eq_right]
  calc _ = ∑ x, fh (x k) * V x * h (x + st3 (2 * L) k) - ∑ x, fh (x k) * V x * h x := by rw [← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    _ = ∑ x, (fh (x k - 1) - fh (x k)) * (V x * h x) := by rw [e1, ← sum_sub_distrib]; exact sum_congr rfl fun x _ => by ring
    _ = ∑ x, ((if x k = (L : ZMod (2 * L)) then V x * h x else 0) - (if x k = 0 then V x * h x else 0)) := by
        refine sum_congr rfl fun x _ => ?_
        rw [fh_step]; split_ifs <;> ring
    _ = _ := by
        rw [sum_sub_distrib, e2, ← sum_sub_distrib]
        exact sum_congr rfl fun x _ => by split_ifs <;> ring

/-- A sum over a circle, by halves. -/
lemma half_sum (k : Fin 3) (F : (Fin 3 → ZMod (2 * L)) → ℝ) : ∑ x, F x = ∑ x, fh (x k) * (F x + F (x + L • st3 (2 * L) k)) := by
  have e1 : ∑ x, fh (x k) * F (x + L • st3 (2 * L) k) = ∑ x, fh (x k + (L : ZMod (2 * L))) * F x := by
    rw [← shift_sum (fun x => fh (x k + (L : ZMod (2 * L))) * F x) (L • st3 (2 * L) k)]
    refine sum_congr rfl fun x _ => ?_
    simp only [n3_self]
    congr 2
    have : ((L : ZMod (2 * L)) + (L : ZMod (2 * L))) = 0 := by
      have := ZMod.natCast_self (2 * L); push_cast at this; linear_combination this
    rw [add_assoc, this, add_zero]
  simp only [mul_add, sum_add_distrib]
  rw [e1, ← sum_add_distrib]
  exact sum_congr rfl fun x _ => by rw [← add_mul, fh_half, one_mul]

/-- **The flux that ends in the layer is odd.** -/
theorem odd_flux {u : (Fin 3 → ZMod (2 * L)) → ℝ} {f : Fin 3 → Fin 3 → (Fin 3 → ZMod (2 * L)) → ℝ} {φ : (Fin 3 → ZMod (2 * L)) → Fin 3 → ℝ} {w : ZMod L}
    (hφ : ∀ i j x, f i j x - rnd (st3 (2 * L)) φ i j x ∈ turns)
    (u0 : ∀ x, u (x + L • st3 (2 * L) 0) = u x) (u1 : ∀ x, u (x + L • st3 (2 * L) 1) = u x) (u2 : ∀ x, u (x + L • st3 (2 * L) 2) = -u x)
    (f0 : ∀ i j x, f i j (x + L • st3 (2 * L) 0) = f i j x) (f1 : ∀ i j x, f i j (x + L • st3 (2 * L) 1) = f i j x) (f2 : ∀ i j x, f i j (x + L • st3 (2 * L) 2) = -f i j x)
    (hd : ∀ x, |u x| < 1 / 4 → ends (st3 (2 * L)) f x = 0)
    (p0 : ∀ x, φ (x + L • st3 (2 * L) 0) 1 - φ x 1 - (if hf L (x 1) = w then π else 0) ∈ turns) (p1 : ∀ x, φ (x + L • st3 (2 * L) 1) 0 - φ x 0 ∈ turns) :
    8 * π ^ 2 ≤ |∑ x, ang (u x) * ends (st3 (2 * L)) f x| := by
  set s := st3 (2 * L) with hs
  have hπ := pi_pos
  -- whole numbers of ends
  have hm : ∀ x, ∃ n : ℤ, ends s f x = n * (2 * π) := fun x => by
    refine mem_turns.1 ?_
    have h1 : ends s f x = ((f 0 1 (x + s 2) - rnd s φ 0 1 (x + s 2)) - (f 0 1 x - rnd s φ 0 1 x)) - ((f 0 2 (x + s 1) - rnd s φ 0 2 (x + s 1)) - (f 0 2 x - rnd s φ 0 2 x)) +
        ((f 1 2 (x + s 0) - rnd s φ 1 2 (x + s 0)) - (f 1 2 x - rnd s φ 1 2 x)) := by
      have := ends_rnd s φ x
      unfold ends at this ⊢; linarith
    rw [h1]
    exact turns.add_mem (turns.sub_mem (turns.sub_mem (hφ _ _ _) (hφ _ _ _)) (turns.sub_mem (hφ _ _ _) (hφ _ _ _))) (turns.sub_mem (hφ _ _ _) (hφ _ _ _))
  choose m hm using hm
  have e0 : ∀ x, ends s f (x + L • s 0) = ends s f x := fun x => by
    unfold ends; simp only [add_right_comm x (L • s 0), f0]
  have e1 : ∀ x, ends s f (x + L • s 1) = ends s f x := fun x => by
    unfold ends; simp only [add_right_comm x (L • s 1), f1]
  have e2 : ∀ x, ends s f (x + L • s 2) = -ends s f x := fun x => by
    unfold ends; simp only [add_right_comm x (L • s 2), f2]; ring
  -- the sum, by halves
  set g : (Fin 3 → ZMod (2 * L)) → ℝ := fun x => ang (u x) * ends s f x with hg
  have g0 : ∀ x, g (x + L • s 0) = g x := fun x => by simp only [hg, u0, e0]
  have g1 : ∀ x, g (x + L • s 1) = g x := fun x => by simp only [hg, u1, e1]
  have g2 : ∀ x, g x + g (x + L • s 2) = (2 * ang (u x) - π) * ends s f x := fun x => by simp only [hg, u2, e2, ang_neg]; ring
  have v01 : ∀ x : Fin 3 → ZMod (2 * L), (x + L • s 1) 0 = x 0 := n3_ne L (by decide)
  have v02 : ∀ x : Fin 3 → ZMod (2 * L), (x + L • s 2) 0 = x 0 := n3_ne L (by decide)
  have v12 : ∀ x : Fin 3 → ZMod (2 * L), (x + L • s 2) 1 = x 1 := n3_ne L (by decide)
  have N1 : ∑ x, g x = ∑ x, fh (x 0) * (fh (x 1) * (fh (x 2) * (4 * ((2 * ang (u x) - π) * ends s f x)))) := by
    rw [half_sum 0 g, half_sum 1, half_sum 2]
    rw [show (∑ x, fh (x 0) * (fh (x 1) * (fh (x 2) * (4 * ((2 * ang (u x) - π) * ends s f x))))) = ∑ x, fh (x 2) * (fh (x 1) * (fh (x 0) * (4 * ((2 * ang (u x) - π) * ends s f x)))) from sum_congr rfl fun x _ => by ring]
    refine sum_congr rfl fun x _ => ?_
    simp only [← hs, v01, v02, v12, g0, g1, ← g2]
    ring
  -- each term is a whole number times `2π²`, odd with the end
  have sg : ∀ x, ∃ n : ℤ, (2 * ang (u x) - π) * ends s f x = (m x + 2 * n) * (2 * π ^ 2) := fun x => by
    by_cases h1 : |u x| < 1 / 4
    · refine ⟨0, ?_⟩
      have h2 := hd x h1
      have h3 : (m x : ℝ) = 0 := by
        have := hm x; rw [h2] at this
        rcases mul_eq_zero.1 this.symm with h | h
        · exact h
        · linarith
      rw [h2, h3]; simp
    · rcases le_abs.1 (not_lt.1 h1) with h2 | h2
      · exact ⟨-m x, by rw [ang_hi h2, hm]; push_cast; ring⟩
      · exact ⟨0, by rw [ang_lo (by linarith), hm]; push_cast; ring⟩
  choose n hn using sg
  -- the ends in one half
  set D : (Fin 3 → ZMod (2 * L)) → Prop := fun x => (x 0).val < L ∧ (x 1).val < L ∧ (x 2).val < L with hD
  classical
  have fhD : ∀ x : Fin 3 → ZMod (2 * L), ∀ r : ℝ, fh (x 0) * (fh (x 1) * (fh (x 2) * r)) = if D x then r else 0 := fun x r => by
    unfold fh
    by_cases a : (x 0).val < L <;> by_cases b : (x 1).val < L <;> by_cases c : (x 2).val < L <;> simp [hD, a, b, c]
  set M₀ : ℤ := ∑ x, if D x then m x else 0 with hM₀
  set M₁ : ℤ := ∑ x, if D x then n x else 0 with hM₁
  have N2 : ∑ x, g x = 8 * π ^ 2 * ((M₀ + 2 * M₁ : ℤ) : ℝ) := by
    rw [N1]
    simp only [fhD, hn]
    rw [hM₀, hM₁]; push_cast
    rw [mul_add, mul_sum, mul_left_comm, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    split_ifs <;> push_cast <;> ring
  -- they are odd
  have T0 : ∑ x, fh (x 0) * (fh (x 1) * (fh (x 2) * ends s f x)) = -2 * ∑ x : Fin 3 → ZMod (2 * L), (if x 2 = 0 then fh (x 0) * fh (x 1) * f 0 1 x else 0) := by
    have a2 := box_sum (L := L) 2 (V := fun x => fh (x 0) * fh (x 1)) (h := f 0 1) fun x => by simp only [st3_ne (show (0 : Fin 3) ≠ 2 by decide), st3_ne (show (1 : Fin 3) ≠ 2 by decide)]
    have a1 := box_sum (L := L) 1 (V := fun x => fh (x 0) * fh (x 2)) (h := f 0 2) fun x => by simp only [st3_ne (show (0 : Fin 3) ≠ 1 by decide), st3_ne (show (2 : Fin 3) ≠ 1 by decide)]
    have a0 := box_sum (L := L) 0 (V := fun x => fh (x 1) * fh (x 2)) (h := f 1 2) fun x => by simp only [st3_ne (show (1 : Fin 3) ≠ 0 by decide), st3_ne (show (2 : Fin 3) ≠ 0 by decide)]
    simp only [← hs, f0, f1, f2, sub_self, mul_zero, ite_self, sum_const_zero] at a0 a1 a2
    calc _ = ∑ x, fh (x 2) * (fh (x 0) * fh (x 1)) * (f 0 1 (x + s 2) - f 0 1 x) - ∑ x, fh (x 1) * (fh (x 0) * fh (x 2)) * (f 0 2 (x + s 1) - f 0 2 x) + ∑ x, fh (x 0) * (fh (x 1) * fh (x 2)) * (f 1 2 (x + s 0) - f 1 2 x) := by
          rw [← sum_sub_distrib, ← sum_add_distrib]
          exact sum_congr rfl fun x _ => by unfold ends; ring
      _ = _ := by
          rw [a0, a1, a2, mul_sum, sub_zero, add_zero]
          exact sum_congr rfl fun x _ => by split_ifs <;> ring
  -- one sheet
  have T1 : (∑ x : Fin 3 → ZMod (2 * L), (if x 2 = 0 then fh (x 0) * fh (x 1) * f 0 1 x else 0)) - π ∈ turns := by
    have W : ∀ (P : Prop) [Decidable P] (a b r : ℝ), (a = 0 ∨ a = 1) → (b = 0 ∨ b = 1) → r ∈ turns → (if P then a * b * r else 0) ∈ turns := fun P _ a b r ha hb hr => by
      split_ifs
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp only [zero_mul, mul_zero, one_mul, mul_one] <;> first | exact hr | exact turns.zero_mem
      · exact turns.zero_mem
    have fh01 : ∀ z : ZMod (2 * L), fh z = 0 ∨ fh z = 1 := fun z => by unfold fh; split_ifs <;> simp
    have d2 : ∀ (k : Fin 3), k ≠ 2 → ∀ x : Fin 3 → ZMod (2 * L), (x + s k) 2 = x 2 := fun k hk x => st3_ne hk.symm x
    have b0 := box_sum (L := L) 0 (V := fun x => if x 2 = 0 then fh (x 1) else 0) (h := fun x => φ x 1) fun x => by simp only [st3_ne (show (1 : Fin 3) ≠ 0 by decide), st3_ne (show (2 : Fin 3) ≠ 0 by decide)]
    have b1 := box_sum (L := L) 1 (V := fun x => if x 2 = 0 then fh (x 0) else 0) (h := fun x => φ x 0) fun x => by simp only [st3_ne (show (0 : Fin 3) ≠ 1 by decide), st3_ne (show (2 : Fin 3) ≠ 1 by decide)]
    have c1 : (∑ x : Fin 3 → ZMod (2 * L), (if x 2 = 0 then fh (x 0) * fh (x 1) * f 0 1 x else 0)) =
        ∑ x : Fin 3 → ZMod (2 * L), (if x 2 = 0 then fh (x 0) * fh (x 1) * (f 0 1 x - rnd s φ 0 1 x) else 0) +
          (∑ x, fh (x 0) * (if x 2 = 0 then fh (x 1) else 0) * (φ (x + s 0) 1 - φ x 1) - ∑ x, fh (x 1) * (if x 2 = 0 then fh (x 0) else 0) * (φ (x + s 1) 0 - φ x 0)) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      unfold rnd
      split_ifs <;> ring
    have c2 : (∑ x : Fin 3 → ZMod (2 * L), (if x 0 = 0 then (if x 2 = 0 then fh (x 1) else 0) * (φ (x + L • s 0) 1 - φ x 1) else 0)) - π ∈ turns := by
      have q1 : ∑ x : Fin 3 → ZMod (2 * L), (if x 0 = 0 then (if x 2 = 0 then fh (x 1) else 0) * (if hf L (x 1) = w then π else 0) else 0) = π := by
        have hL := NeZero.pos L
        set y : Fin 3 → ZMod (2 * L) := ![0, (w.val : ZMod (2 * L)), 0] with hy
        have hyv : ((w.val : ZMod (2 * L))).val = w.val := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by have := ZMod.val_lt w; omega)]
        rw [sum_eq_single y]
        · have h1 : hf L (y 1) = w := by show hf L (w.val : ZMod (2 * L)) = w; rw [map_natCast, ZMod.natCast_zmod_val]
          have h2 : fh (y 1) = 1 := by show fh ((w.val : ZMod (2 * L))) = 1; unfold fh; rw [hyv, if_pos (ZMod.val_lt w)]
          rw [if_pos (show y 0 = 0 from rfl), if_pos (show y 2 = 0 from rfl), h2, if_pos h1, one_mul]
        · intro x _ hx
          by_cases h1 : x 0 = 0
          · by_cases h2 : x 2 = 0
            · by_cases h3 : (x 1).val < L
              · by_cases h4 : hf L (x 1) = w
                · refine absurd ?_ hx
                  have h5 : (x 1).val = w.val := by
                    have : hf L (x 1) = ((x 1).val : ZMod L) := by conv_lhs => rw [← ZMod.natCast_zmod_val (x 1), map_natCast]
                    rw [this] at h4; rw [← h4, ZMod.val_natCast, Nat.mod_eq_of_lt h3]
                  funext k
                  fin_cases k
                  · exact h1
                  · show x 1 = (w.val : ZMod (2 * L)); rw [← h5, ZMod.natCast_zmod_val]
                  · exact h2
                · rw [if_neg h4]; simp
              · unfold fh; rw [if_neg h3]; simp
            · rw [if_neg h2]; simp
          · rw [if_neg h1]
        · intro h; exact absurd (mem_univ _) h
      rw [← q1, ← sum_sub_distrib]
      refine turns.sum_mem fun x _ => ?_
      have := W (x 0 = 0 ∧ x 2 = 0) 1 (fh (x 1)) _ (Or.inr rfl) (fh01 _) (p0 x)
      convert this using 1
      by_cases h1 : x 0 = 0 <;> by_cases h2 : x 2 = 0 <;> simp [h1, h2] <;> split_ifs <;> ring
    have c3 : (∑ x : Fin 3 → ZMod (2 * L), (if x 1 = 0 then (if x 2 = 0 then fh (x 0) else 0) * (φ (x + L • s 1) 0 - φ x 0) else 0)) ∈ turns := by
      refine turns.sum_mem fun x _ => ?_
      have := W (x 1 = 0 ∧ x 2 = 0) 1 (fh (x 0)) _ (Or.inr rfl) (fh01 _) (p1 x)
      convert this using 1
      by_cases h1 : x 1 = 0 <;> by_cases h2 : x 2 = 0 <;> simp [h1, h2]
    rw [c1, hs, b0, b1, ← hs]
    have c4 := turns.sum_mem fun (x : Fin 3 → ZMod (2 * L)) (_ : x ∈ univ) => W (x 2 = 0) (fh (x 0)) (fh (x 1)) _ (fh01 _) (fh01 _) (hφ 0 1 x)
    have := turns.add_mem c4 (turns.sub_mem c2 c3)
    convert this using 1
    ring
  obtain ⟨q, hq⟩ := mem_turns.1 T1
  have odd : M₀ = -(1 + 2 * q) := by
    have h1 : (M₀ : ℝ) * (2 * π) = -(1 + 2 * q) * (2 * π) := by
      have h2 : (M₀ : ℝ) * (2 * π) = ∑ x, fh (x 0) * (fh (x 1) * (fh (x 2) * ends s f x)) := by
        simp only [fhD, hm]
        rw [hM₀]; push_cast; rw [sum_mul]
        exact sum_congr rfl fun x _ => by split_ifs <;> push_cast <;> ring
      rw [h2, T0]
      linear_combination -2 * hq
    have h3 := mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) h1
    exact_mod_cast h3
  rw [N2, abs_mul, abs_of_pos (by positivity)]
  have h5 : (1 : ℝ) ≤ |((M₀ + 2 * M₁ : ℤ) : ℝ)| := by
    have : M₀ + 2 * M₁ ≠ 0 := by rw [odd]; omega
    exact_mod_cast Int.one_le_abs this
  calc 8 * π ^ 2 = 8 * π ^ 2 * 1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)

end RH.ClogLimit

end

#print axioms RH.ClogLimit.odd_flux
