import Vendor.Whole.Dec29.FractalFabric.Charge
import Vendor.Whole.Dec29.FractalFabric.Least

/-!
# A field as a path of slices that closes up to a turn

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens".

A field on a block is a path of fields `c 0, c 1, …, c L` on a slice, with no links in the direction of the path, that comes back up to a change of frame `P`, the turn: `c L = gauge P (c 0)`.

* `fld`: the field on the block of a path and its turn. `curl_space`, `curl_time`: its curls are those of the slices, and the steps of the path.
* **`move`**: when the path and the turn are moved, the charge changes by at most the speed of the slices against all of the curl, and the speed of the turn against the curl on the three slices where it closes.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset

section turn

variable {T : Type*} [AddCommGroup T] [Fintype T] (s : Fin 3 → T) (L : ℕ) [NeZero L]

/-- The four steps: three in the slice, one along the path. -/
def stT : Fin 4 → T × ZMod L := Fin.snoc (fun k => (s k, 0)) (0, 1)

variable {L}

/-- The field of a path and its turn. -/
def fld (c : ℕ → T → Fin 3 → Q) (P : T → Q) : T × ZMod L → Fin 4 → Q := fun z => Fin.snoc (c z.2.val z.1) (if z.2 + 1 = 0 then P z.1 else 1)

omit [Fintype T] in
@[simp] lemma stT_space (k : Fin 3) : stT s L k.castSucc = (s k, 0) := Fin.snoc_castSucc _ _ _
omit [Fintype T] in
@[simp] lemma stT_time : stT s L (Fin.last 3) = (0, 1) := Fin.snoc_last _ _
omit [AddCommGroup T] [Fintype T] in
@[simp] lemma fld_space (c : ℕ → T → Fin 3 → Q) (P : T → Q) (z : T × ZMod L) (k : Fin 3) : fld c P z k.castSucc = c z.2.val z.1 k := Fin.snoc_castSucc _ _ _
omit [AddCommGroup T] [Fintype T] in
@[simp] lemma fld_time (c : ℕ → T → Fin 3 → Q) (P : T → Q) (z : T × ZMod L) : fld c P z (Fin.last 3) = if z.2 + 1 = 0 then P z.1 else 1 := Fin.snoc_last _ _

omit [Fintype T] in
lemma curl_space (c : ℕ → T → Fin 3 → Q) (P : T → Q) (i j : Fin 3) (z : T × ZMod L) : curl (stT s L) (fld c P) i.castSucc j.castSucc z = curl s (c z.2.val) i j z.1 := by
  unfold curl; simp

omit [NeZero L] in
lemma val_last [NeZero L] {t : ZMod L} (h : t + 1 = 0) : t.val + 1 = L := by
  have h1 := ZMod.val_lt t
  have h2 : ((t.val + 1 : ℕ) : ZMod L) = 0 := by push_cast; rw [ZMod.natCast_zmod_val]; exact h
  have h3 := (ZMod.natCast_eq_zero_iff _ _).1 h2
  exact le_antisymm h1 (Nat.le_of_dvd (Nat.succ_pos _) h3)

lemma val_next {t : ZMod L} (h : t + 1 ≠ 0) : (t + 1).val = t.val + 1 := by
  have h1 := ZMod.val_lt t
  have h2 : t + 1 = ((t.val + 1 : ℕ) : ZMod L) := by push_cast; rw [ZMod.natCast_zmod_val]
  have h3 : t.val + 1 ≠ L := fun h3 => h (by rw [h2, h3]; exact ZMod.natCast_self L)
  rw [h2, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]

omit [Fintype T] in
lemma curl_time {c : ℕ → T → Fin 3 → Q} {P : T → Q} (hP : ∀ x, P x ≠ 0) (hc : c L = gauge s P (c 0)) (k : Fin 3) (z : T × ZMod L) :
    curl (stT s L) (fld c P) k.castSucc (Fin.last 3) z = (c z.2.val z.1 k - c (z.2.val + 1) z.1 k) * (if z.2 + 1 = 0 then P (z.1 + s k) else 1) := by
  unfold curl
  simp only [fld_space, fld_time, stT_space, stT_time, Prod.fst_add, Prod.snd_add, add_zero]
  by_cases h : z.2 + 1 = 0
  · simp only [h, if_true]
    rw [ZMod.val_zero, val_last h, hc]
    unfold gauge
    rw [sub_mul, mul_assoc (_ * _), inv_mul_cancel₀ (hP _), mul_one]
  · simp only [h, if_false]
    rw [val_next h]; simp

/-- The curl of a field at a site: the slices, and the steps of the path. -/
lemma size_fld {c : ℕ → T → Fin 3 → Q} {P : T → Q} (hP : ∀ x, P x ≠ 0) (hc : c L = gauge s P (c 0)) (z : T × ZMod L) :
    size (stT s L) (fld c P) z ^ 2 = ∑ i, ∑ j, ‖curl s (c z.2.val) i j z.1‖ ^ 2 + 2 * ∑ k, ‖(c z.2.val z.1 k - c (z.2.val + 1) z.1 k) * (if z.2 + 1 = 0 then P (z.1 + s k) else 1)‖ ^ 2 := by
  rw [size_sq, Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc (n := 3), curl_space, curl_time s hP hc, curl_self, curl_swap (stT s L) (fld c P) (Fin.castSucc _) (Fin.last 3), norm_neg, norm_zero, sum_add_distrib]
  ring

omit [Fintype T] in
lemma emb_snd (v : Fin 4 → ℤ) : (emb (stT s L) v).2 = (v 3 : ZMod L) := by
  have h : emb (stT s L) v = ∑ k : Fin 3, v k.castSucc • stT s L k.castSucc + v (Fin.last 3) • stT s L (Fin.last 3) := Fin.sum_univ_castSucc fun i => v i • stT s L i
  have h1 : ∀ k : Fin 3, (v k.castSucc • stT s L k.castSucc).2 = 0 := fun k => by rw [stT_space, Prod.smul_mk, smul_zero]
  have h2 : (v (Fin.last 3) • stT s L (Fin.last 3)).2 = (v (Fin.last 3) : ZMod L) := by rw [stT_time, Prod.smul_mk, zsmul_eq_mul, mul_one]
  rw [h, Prod.snd_add, Prod.snd_sum, sum_congr rfl fun k _ => h1 k, sum_const_zero, zero_add, h2]; rfl

lemma box_card : (box : Finset (Fin 4 → ℤ)).card = 81 := by decide +kernel

/-- What is seen on the three slices where the path closes. -/
def seam (g : T × ZMod L → ℝ) : ℝ := ∑ x, g (x, 0) + ∑ x, g (x, -1) + ∑ x, g (x, -2)

/-- **Moving a path and its turn.** -/
theorem move {c v : ℝ → ℕ → T → Fin 3 → Q} {m dm : ℝ → T → Q} {Λ : ℝ} {g : T × ZMod L → ℝ}
    (hc : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t < L, ∀ x k, HasDerivAt (fun r => c r t x k) (v r t x k) r) (hm : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x, HasDerivAt (fun r => m r x) (dm r x) r)
    (c1 : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t < L, ∀ x k, ‖c r t x k‖ ≤ 2) (c2 : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t < L, ∀ x k, 1 / 2 ≤ ‖c r t x k‖)
    (m1 : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖m r x‖ ≤ 2) (m2 : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x, 1 / 2 ≤ ‖m r x‖)
    (hv : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ t < L, ∀ x k, ‖v r t x k‖ ≤ Λ) (hd : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ x, ‖dm r x‖ ≤ 2)
    (hg : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ z, size (stT s L) (fld (c r) (m r)) z ^ 2 ≤ g z) :
    |charge (stT s L) (fld (c 1) (m 1)) - charge (stT s L) (fld (c 0) (m 0))| ≤ 10 ^ 6 * (243 * Λ * ∑ z, g z + 162 * seam g) := by
  have g0 : ∀ z, 0 ≤ g z := fun z => (sq_nonneg _).trans (hg 0 (by simp) z)
  have hΛ : ∀ x : T, 0 ≤ Λ := fun x => (norm_nonneg _).trans (hv 0 (by simp) 0 (NeZero.pos L) x 0)
  have cases4 : ∀ {p : Fin 4 → Prop}, (∀ k : Fin 3, p k.castSucc) → p (Fin.last 3) → ∀ μ, p μ := fun h1 h2 μ => Fin.lastCases h2 h1 μ
  refine charge_path (stT s L) (V := fun r => fld (c r) (m r)) (v := fun r z => Fin.snoc (v r z.2.val z.1) (if z.2 + 1 = 0 then dm r z.1 else 0)) ?_ ?_ ?_ ?_
  · intro r hr z μ
    refine cases4 (p := fun μ => HasDerivAt (fun r => fld (c r) (m r) z μ) ((Fin.snoc (v r z.2.val z.1) (if z.2 + 1 = 0 then dm r z.1 else 0) : Fin 4 → Q) μ) r) (fun k => ?_) ?_ μ
    · simp only [fld_space, Fin.snoc_castSucc]; exact hc r hr _ (ZMod.val_lt _) _ _
    · simp only [fld_time, Fin.snoc_last]
      split_ifs
      · exact hm r hr _
      · exact hasDerivAt_const _ _
  · intro r hr z μ
    refine cases4 (p := fun μ => ‖fld (c r) (m r) z μ‖ ≤ 2) (fun k => ?_) ?_ μ
    · simp only [fld_space]; exact c1 r hr _ (ZMod.val_lt _) _ _
    · simp only [fld_time]; split_ifs
      · exact m1 r hr _
      · rw [norm_one]; norm_num
  · intro r hr z μ
    refine cases4 (p := fun μ => 1 / 2 ≤ ‖fld (c r) (m r) z μ‖) (fun k => ?_) ?_ μ
    · simp only [fld_space]; exact c2 r hr _ (ZMod.val_lt _) _ _
    · simp only [fld_time]; split_ifs
      · exact m2 r hr _
      · rw [norm_one]; norm_num
  · intro r hr
    have ha : ∀ z, around (stT s L) (fld (c r) (m r)) z ≤ ∑ w ∈ box, g (z + emb (stT s L) w) := fun z => sum_le_sum fun w _ => hg r hr _
    have hb : ∑ z, ∑ w ∈ box, g (z + emb (stT s L) w) = 81 * ∑ z, g z := by
      rw [sum_comm]; simp only [shift_sum g]; rw [sum_const, box_card, nsmul_eq_mul]; norm_num
    have hG : 0 ≤ ∑ z, g z := sum_nonneg fun z _ => g0 z
    rw [Fin.sum_univ_castSucc]
    have p1 : ∀ k : Fin 3, pull (stT s L) (fld (c r) (m r)) (fun z => Fin.snoc (v r z.2.val z.1) (if z.2 + 1 = 0 then dm r z.1 else 0)) k.castSucc ≤ Λ * (81 * ∑ z, g z) := fun k => by
      unfold pull
      simp only [Fin.snoc_castSucc]
      rw [← hb, mul_sum]
      exact sum_le_sum fun z _ => mul_le_mul (hv r hr _ (ZMod.val_lt _) _ _) (ha z) (around_nonneg _ _ _) (hΛ z.1)
    have p2 : pull (stT s L) (fld (c r) (m r)) (fun z => Fin.snoc (v r z.2.val z.1) (if z.2 + 1 = 0 then dm r z.1 else 0)) (Fin.last 3) ≤ 162 * seam g := by
      unfold pull
      simp only [Fin.snoc_last]
      have q1 : ∀ z : T × ZMod L, ‖(if z.2 + 1 = 0 then dm r z.1 else 0 : Q)‖ * around (stT s L) (fld (c r) (m r)) z ≤ if z.2 = -1 then 2 * ∑ w ∈ box, g (z + emb (stT s L) w) else 0 := fun z => by
        by_cases h : z.2 + 1 = 0
        · rw [if_pos h, if_pos (eq_neg_of_add_eq_zero_left h)]
          exact mul_le_mul (hd r hr _) (ha z) (around_nonneg _ _ _) (by norm_num)
        · rw [if_neg h, if_neg fun h1 => h (by rw [h1]; ring), norm_zero, zero_mul]
      refine (sum_le_sum fun z _ => q1 z).trans ?_
      rw [Fintype.sum_prod_type]
      simp only [sum_ite_eq', mem_univ, if_true]
      rw [← mul_sum, sum_comm]
      have q2 : ∀ w ∈ box, ∑ x : T, g ((x, -1) + emb (stT s L) w) ≤ seam g := fun w hw => by
        have e1 : ∀ x : T, ((x, -1) + emb (stT s L) w : T × ZMod L) = (x + (emb (stT s L) w).1, -1 + (w 3 : ZMod L)) := fun x => by rw [← emb_snd s]; rfl
        simp only [e1]
        rw [shift_sum fun x => g (x, -1 + (w 3 : ZMod L))]
        have n0 : 0 ≤ ∑ x : T, g (x, 0) := sum_nonneg fun x _ => g0 _
        have n1 : 0 ≤ ∑ x : T, g (x, -1) := sum_nonneg fun x _ => g0 _
        have n2 : 0 ≤ ∑ x : T, g (x, -2) := sum_nonneg fun x _ => g0 _
        have h3 := Fintype.mem_piFinset.1 hw 3
        simp only [mem_insert, mem_singleton] at h3
        unfold seam
        rcases h3 with h | h | h <;> rw [h]
        · rw [show (-1 + ((-1 : ℤ) : ZMod L)) = -2 by push_cast; ring]; linarith
        · rw [show (-1 + ((0 : ℤ) : ZMod L)) = -1 by push_cast; ring]; linarith
        · rw [show (-1 + ((1 : ℤ) : ZMod L)) = 0 by push_cast; ring]; linarith
      refine (mul_le_mul_of_nonneg_left (sum_le_sum q2) (by norm_num)).trans_eq ?_
      rw [sum_const, box_card, nsmul_eq_mul]; ring
    refine (add_le_add (sum_le_sum fun k _ => p1 k) p2).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

end turn

end RH.ClogLimit

end

#print axioms RH.ClogLimit.size_fld
#print axioms RH.ClogLimit.move
