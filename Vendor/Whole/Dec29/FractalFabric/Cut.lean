import Vendor.Whole.Dec29.FractalFabric.Tally
import Vendor.Whole.Dec29.FractalFabric.Calm

/-!
# A clog, cut along a slice, is a loop

Tom, 2026-12-29: "Reach π² / Try to prove the cheapest clog tends to π² as the block thickens".

A field with two crossed units on a block of side `L`, cut at a time `t₀`: its slices, each brought back along the links of the fourth direction, are a path that closes with a turn (`pth_loop`). The unit in the plane `0, 1` stays in the slices; the unit in the plane `2, 3` makes the turn change sign half way round (`pth_deck`).

* `put_sum`, `half_circle`: sums over the block as sums over the slices.
* **`cut_bound`**: a field with two crossed units and a calm curl costs at least `64π²` on the double of the block (`π²` on the block), less a small term.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ClogLimit

open Finset Real

section run

variable {A : Type*} [AddCommGroup A] (e : Fin 4 → A)

lemma run_last (U : A → Fin 4 → Q) (μ : Fin 4) (n : ℕ) (x : A) : run e U μ (n + 1) x = run e U μ n x * U (x + n • e μ) μ := by
  induction n generalizing x with
  | zero => simp [run]
  | succ n ih =>
    rw [run, ih, run, mul_assoc]
    congr 3; rw [succ_nsmul]; abel

end run

section put

variable {L : ℕ}

/-- The place `x` of the slice at the time `t`. -/
def put (x : Fin 3 → ZMod (2 * L)) (t : ZMod (2 * L)) : Site (2 * L) := Fin.snoc x t

@[simp] lemma put_space (x : Fin 3 → ZMod (2 * L)) (t : ZMod (2 * L)) (k : Fin 3) : put x t k.castSucc = x k := Fin.snoc_castSucc (α := fun _ => ZMod (2 * L)) _ _ _
@[simp] lemma put_last (x : Fin 3 → ZMod (2 * L)) (t : ZMod (2 * L)) : put x t (Fin.last 3) = t := Fin.snoc_last (α := fun _ => ZMod (2 * L)) _ _

lemma put_nstep (n : ℕ) (x : Fin 3 → ZMod (2 * L)) (t : ZMod (2 * L)) (k : Fin 3) : put (x + n • st3 (2 * L) k) t = put x t + n • stp (2 * L) k.castSucc := by
  funext i
  rw [Pi.add_apply, nstp]
  cases i using Fin.lastCases with
  | last => rw [put_last, put_last, if_neg (Fin.castSucc_lt_last k).ne', add_zero]
  | cast j => rw [put_space, put_space, Pi.add_apply, nst3]; simp only [Fin.castSucc_inj]

lemma put_step (x : Fin 3 → ZMod (2 * L)) (t : ZMod (2 * L)) (k : Fin 3) : put (x + st3 (2 * L) k) t = put x t + stp (2 * L) k.castSucc := by
  have := put_nstep 1 x t k; rwa [one_smul, one_smul] at this

lemma put_time (n : ℕ) (x : Fin 3 → ZMod (2 * L)) (t : ZMod (2 * L)) : put x (t + (n : ZMod (2 * L))) = put x t + n • stp (2 * L) (Fin.last 3) := by
  funext i
  rw [Pi.add_apply, nstp]
  cases i using Fin.lastCases with
  | last => rw [put_last, put_last, if_pos rfl]
  | cast j => rw [put_space, put_space, if_neg (Fin.castSucc_lt_last j).ne, add_zero]

/-- The places of the block, slice by slice. -/
def putE : (Fin 3 → ZMod (2 * L)) × ZMod (2 * L) ≃ Site (2 * L) where
  toFun p := put p.1 p.2
  invFun y := (fun k => y k.castSucc, y (Fin.last 3))
  left_inv p := Prod.ext (funext fun k => put_space p.1 p.2 k) (put_last p.1 p.2)
  right_inv y := by
    show put (fun k => y k.castSucc) (y (Fin.last 3)) = y
    funext i
    cases i using Fin.lastCases with
    | last => rw [put_last]
    | cast j => rw [put_space]

variable [NeZero L]

lemma put_sum (F : Site (2 * L) → ℝ) : ∑ y, F y = ∑ x, ∑ t, F (put x t) := by
  rw [← Equiv.sum_comp putE F, Fintype.sum_prod_type]; rfl

/-- **A sum over the whole circle of something that repeats half way round.** -/
lemma half_circle {g : ZMod (2 * L) → ℝ} (hg : ∀ t, g (t + (L : ZMod (2 * L))) = g t) (a : ZMod (2 * L)) : ∑ t, g t = 2 * ∑ i ∈ range L, g (a + (i : ZMod (2 * L))) := by
  have h1 : ∑ i ∈ range (2 * L), g (a + (i : ZMod (2 * L))) = ∑ t, g t := by
    rw [← Equiv.sum_comp (Equiv.addLeft a) g]
    exact sum_nbij' (fun i => (i : ZMod (2 * L))) (fun z => z.val) (fun _ _ => mem_univ _) (fun z _ => mem_range.2 (ZMod.val_lt z)) (fun i hi => ZMod.val_cast_of_lt (mem_range.1 hi)) (fun z _ => ZMod.natCast_zmod_val z) fun i _ => rfl
  have h2 : range (2 * L) = range (L + L) := by rw [two_mul]
  rw [← h1, h2, sum_range_add]
  refine Eq.trans ?_ (two_mul _).symm
  congr 1
  exact sum_congr rfl fun i _ => by rw [← hg (a + (i : ZMod (2 * L)))]; congr 1; push_cast; ring

end put

section cut

variable {L : ℕ} [NeZero L] {w w' : ZMod L} {U : Site (2 * L) → Fin 4 → Q}

/-- The slice at a time. -/
def slc (U : Site (2 * L) → Fin 4 → Q) (t : ZMod (2 * L)) : (Fin 3 → ZMod (2 * L)) → Fin 3 → Q := fun x k => U (put x t) k.castSucc

/-- The links of the fourth direction, from the cut on. -/
def bak (U : Site (2 * L) → Fin 4 → Q) (t₀ : ZMod (2 * L)) (n : ℕ) : (Fin 3 → ZMod (2 * L)) → Q := fun x => run (stp (2 * L)) U (Fin.last 3) n (put x t₀)

/-- **The path of slices.** -/
def pth (U : Site (2 * L) → Fin 4 → Q) (t₀ : ZMod (2 * L)) (n : ℕ) : (Fin 3 → ZMod (2 * L)) → Fin 3 → Q := gauge (st3 (2 * L)) (bak U t₀ n) (slc U (t₀ + (n : ZMod (2 * L))))

/-- The curl seen from a place of the slice, along the path. -/
def seen (U : Site (2 * L) → Fin 4 → Q) (t₀ : ZMod (2 * L)) (x : Fin 3 → ZMod (2 * L)) : ℝ := ∑ i ∈ range L, size (stp (2 * L)) U (put x (t₀ + (i : ZMod (2 * L))))

omit [NeZero L] in
lemma slc_curl (t : ZMod (2 * L)) (i j : Fin 3) (x : Fin 3 → ZMod (2 * L)) : curl (st3 (2 * L)) (slc U t) i j x = curl (stp (2 * L)) U i.castSucc j.castSucc (put x t) := by
  unfold curl slc; rw [put_step, put_step]

variable (h : Crossed L w w' U)
include h

omit [NeZero L] in
lemma bak_unit (t₀ : ZMod (2 * L)) (n : ℕ) (x : Fin 3 → ZMod (2 * L)) : ‖bak U t₀ n x‖ = 1 := run_unit _ h.unit _ _ _

omit [NeZero L] in
lemma pth_curl (t₀ : ZMod (2 * L)) (n : ℕ) (i j : Fin 3) (x : Fin 3 → ZMod (2 * L)) : ‖curl (st3 (2 * L)) (pth U t₀ n) i j x‖ = ‖curl (stp (2 * L)) U i.castSucc j.castSucc (put x (t₀ + (n : ZMod (2 * L))))‖ := by
  unfold pth
  rw [curl_gauge _ fun x => ne_of_unit (bak_unit h t₀ n x), norm_mul, norm_mul, norm_inv, bak_unit h, bak_unit h, slc_curl]; norm_num

omit [NeZero L] in
lemma pth_step (t₀ : ZMod (2 * L)) (n : ℕ) (x : Fin 3 → ZMod (2 * L)) (k : Fin 3) : ‖pth U t₀ n x k - pth U t₀ (n + 1) x k‖ = ‖curl (stp (2 * L)) U k.castSucc (Fin.last 3) (put x (t₀ + (n : ZMod (2 * L))))‖ := by
  set p := put x (t₀ + (n : ZMod (2 * L))) with hp
  have e1 : ∀ y, bak U t₀ (n + 1) y = bak U t₀ n y * U (put y (t₀ + (n : ZMod (2 * L)))) (Fin.last 3) := fun y => by unfold bak; rw [run_last, put_time]
  have e2 : put x (t₀ + ((n + 1 : ℕ) : ZMod (2 * L))) = p + stp (2 * L) (Fin.last 3) := by
    have := put_time 1 x (t₀ + (n : ZMod (2 * L)))
    rw [one_smul] at this; rw [hp, ← this]; congr 1; push_cast; ring
  have ne := fun y μ => ne_of_unit (h.unit y μ)
  have e3 : pth U t₀ n x k - pth U t₀ (n + 1) x k = bak U t₀ n x * (curl (stp (2 * L)) U k.castSucc (Fin.last 3) p * (U (p + stp (2 * L) k.castSucc) (Fin.last 3))⁻¹) * (bak U t₀ n (x + st3 (2 * L) k))⁻¹ := by
    unfold pth gauge slc curl
    rw [e1, e1, put_step, e2, ← hp, mul_inv_rev, sub_mul, mul_assoc (U p k.castSucc), mul_inv_cancel₀ (ne _ _), mul_one]
    noncomm_ring
  rw [e3, norm_mul, norm_mul, norm_mul, norm_inv, norm_inv, bak_unit h, bak_unit h, h.unit]; norm_num

omit [NeZero L] in
lemma dk_no {ν μ : Fin 4} (h1 : ¬ (ν = 0 ∧ μ = 1)) (h2 : ¬ (ν = 2 ∧ μ = 3)) (x : Site (2 * L)) : dk w w' ν μ x = 1 := by
  unfold dk; exact sgn_false (by tauto)

lemma pth_near (t₀ : ZMod (2 * L)) {n : ℕ} (hn : n ≤ L) (x : Fin 3 → ZMod (2 * L)) (k : Fin 3) : ‖pth U t₀ n x k - pth U t₀ 0 x k‖ ≤ seen U t₀ x := by
  have key : ∀ m : ℕ, ‖pth U t₀ m x k - pth U t₀ 0 x k‖ ≤ ∑ i ∈ range m, size (stp (2 * L)) U (put x (t₀ + (i : ZMod (2 * L)))) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ]
      have h1 := (pth_step h t₀ m x k).le.trans (curl_le_size _ U _ _ _)
      rw [norm_sub_rev] at h1
      calc _ = ‖(pth U t₀ m x k - pth U t₀ 0 x k) + (pth U t₀ (m + 1) x k - pth U t₀ m x k)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add ih h1)
  exact (key n).trans (sum_le_sum_of_subset_of_nonneg (range_mono hn) fun i _ _ => size_nonneg _ _ _)

/-- **The path is a loop.** -/
theorem pth_loop (t₀ : ZMod (2 * L)) {Λ : ℝ} (hs : ∀ x, seen U t₀ x ≤ Λ) : Loop (st3 (2 * L)) L (pth U t₀) (bak U t₀ L) (seen U t₀) Λ where
  cu t x k := by
    unfold pth gauge slc
    rw [norm_mul, norm_mul, norm_inv, bak_unit h, bak_unit h, h.unit]; norm_num
  pu := bak_unit h t₀ L
  close := by
    have e0 : pth U t₀ 0 = slc U t₀ := by
      funext x k; unfold pth gauge bak run; simp
    have e1 : slc U (t₀ + (L : ZMod (2 * L))) = slc U t₀ := by
      funext x k; unfold slc
      rw [put_time, h.deck, dk_no h (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]), one_smul]
    rw [e0]; unfold pth; rw [e1]
  near t ht x k := pth_near h t₀ ht x k
  small := hs

/-- **The two units, seen on the path.** -/
theorem pth_deck (t₀ : ZMod (2 * L)) : Deck w (pth U t₀ 0) (bak U t₀ L) := by
  have e0 : pth U t₀ 0 = slc U t₀ := by funext x k; unfold pth gauge bak run; simp
  have c0 : ((0 : Fin 3).castSucc : Fin 4) = 0 := rfl
  have c1 : ((1 : Fin 3).castSucc : Fin 4) = 1 := rfl
  have c2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
  have k1 : ∀ k : Fin 3, (k.castSucc : Fin 4) = 1 ↔ k = 1 := by decide
  have k3 : ∀ k : Fin 3, ¬ (k.castSucc : Fin 4) = 3 := by decide
  have l1 : ¬ (Fin.last 3 : Fin 4) = 1 := by decide
  have q0 : ∀ y, dk w w' 0 (Fin.last 3) y = 1 := dk_no h (fun a => l1 a.2) (fun a => absurd a.1 (by decide))
  have q1 : ∀ y, dk w w' 1 (Fin.last 3) y = 1 := dk_no h (fun a => absurd a.1 (by decide)) (fun a => absurd a.1 (by decide))
  refine ⟨fun x k => ?_, fun x k => ?_, fun x k => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · rw [e0]; unfold slc
    rw [put_nstep, h.deck, c0]
    congr 1
    unfold dk; refine sgn_congr ?_
    rw [put_space]
    constructor
    · rintro (⟨_, a, b⟩ | ⟨a, _⟩)
      · exact ⟨(k1 k).1 a, by rw [← (k1 k).1 a]; exact b⟩
      · exact absurd a (by decide)
    · rintro ⟨a, b⟩; exact Or.inl ⟨rfl, (k1 k).2 a, by rw [a]; exact b⟩
  · rw [e0]; unfold slc
    rw [put_nstep, h.deck, c1, dk_no h (by simp) (by simp), one_smul]
  · rw [e0]; unfold slc
    rw [put_nstep, h.deck, c2, dk_no h (by simp) (fun a => k3 k a.2), one_smul]
  · unfold bak
    rw [put_nstep, h.run, c0]
    simp only [q0, prod_const_one, one_smul]
  · unfold bak
    rw [put_nstep, h.run, c1]
    simp only [q1, prod_const_one, one_smul]
  · unfold bak
    rw [put_nstep, h.run, c2]
    have hL := NeZero.pos L
    have a1 := arc_sign (L := L) (K := 1) hL one_pos w' (hf L t₀) 0
    have a2 : cut L 1 0 = 0 := by unfold cut; simp
    have a3 : len L 1 0 = L := by unfold len cut; simp
    rw [a2, a3, show sgn (((0 : ℕ) : ZMod 1) = (arc L 1 (w' - hf L t₀).val : ZMod 1)) = -1 from if_pos (Subsingleton.elim _ _)] at a1
    have a4 : ∏ i ∈ range L, dk w w' 2 (Fin.last 3) (put x t₀ + i • stp (2 * L) (Fin.last 3)) = -1 := by
      rw [← a1]
      refine prod_congr rfl fun i _ => ?_
      unfold dk; refine sgn_congr ?_
      rw [Pi.add_apply, nstp, if_pos rfl, put_last, map_add, map_natCast, zero_add]
      constructor
      · rintro (⟨a, _⟩ | ⟨_, _, a⟩)
        · exact absurd a (by decide)
        · exact a
      · intro a; exact Or.inr ⟨rfl, rfl, a⟩
    rw [a4, neg_one_smul]

/-- The curl repeats half way round. -/
lemma size_half (x : Fin 3 → ZMod (2 * L)) (t : ZMod (2 * L)) : size (stp (2 * L)) U (put x (t + (L : ZMod (2 * L)))) = size (stp (2 * L)) U (put x t) := by
  have e1 : ∀ y μ, U (y + L • stp (2 * L) (Fin.last 3)) μ = U y μ := fun y μ => by rw [h.deck, dk_no h (fun a => absurd a.1 (by decide)) (fun a => absurd a.1 (by decide)), one_smul]
  unfold size curl
  rw [put_time]
  simp only [add_right_comm (put x t) (L • stp (2 * L) (Fin.last 3)), e1]

/-- The cost at a site of the path is that of the field. -/
lemma pth_size (t₀ : ZMod (2 * L)) {Λ : ℝ} (hs : ∀ x, seen U t₀ x ≤ Λ) (z : (Fin 3 → ZMod (2 * L)) × ZMod L) :
    size (stT (st3 (2 * L)) L) (fld (pth U t₀) (bak U t₀ L)) z ^ 2 = size (stp (2 * L)) U (put z.1 (t₀ + (z.2.val : ZMod (2 * L)))) ^ 2 := by
  have hl := pth_loop h t₀ hs
  rw [size_fld _ (fun x => ne_of_unit (hl.pu x)) hl.close, size_sq, Fin.sum_univ_castSucc (n := 3)]
  simp only [Fin.sum_univ_castSucc (n := 3), curl_self, curl_swap (stp (2 * L)) U (Fin.castSucc _) (Fin.last 3), norm_neg, norm_zero, sum_add_distrib, pth_curl h]
  have e1 : ∀ k : Fin 3, ‖(pth U t₀ z.2.val z.1 k - pth U t₀ (z.2.val + 1) z.1 k) * (if z.2 + 1 = 0 then bak U t₀ L (z.1 + st3 (2 * L) k) else 1)‖ = ‖curl (stp (2 * L)) U k.castSucc (Fin.last 3) (put z.1 (t₀ + (z.2.val : ZMod (2 * L))))‖ := fun k => by
    rw [norm_mul, pth_step h]
    split_ifs
    · rw [hl.pu, mul_one]
    · rw [norm_one, mul_one]
  simp only [e1]
  ring

end cut

/-! ## The bound -/

lemma pow4 {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) : (∑ i ∈ s, f i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, f i ^ 4 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  have h := pow_sum_div_card_le_sum_pow hf 3
  have hc : (0 : ℝ) < (s.card : ℝ) ^ 3 := by have := hs.card_pos; positivity
  rw [div_le_iff₀ hc] at h
  exact h.trans_eq (mul_comm _ _)

lemma four4 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) : (a + (b + c + d)) ^ 4 ≤ 64 * (a ^ 4 + (b ^ 4 + c ^ 4 + d ^ 4)) := by
  have h := pow4 (univ : Finset (Fin 4)) ![a, b, c, d] (fun i _ => by fin_cases i <;> simpa)
  simp [Fin.sum_univ_four] at h
  have e1 : a + (b + c + d) = a + b + c + d := by ring
  rw [e1]; linarith

/-- The small length: the fourth root of `C/L`. -/
def root4 (C : ℝ) (L : ℕ) : ℝ := √√(C / L)

lemma root4_pow {C : ℝ} (hC : 0 ≤ C) (L : ℕ) : root4 C L ^ 4 = C / L := by
  unfold root4
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg hC (Nat.cast_nonneg _))]

lemma le_root4 {C x : ℝ} (hC : 0 ≤ C) (hx : 0 ≤ x) {L : ℕ} (h : x ^ 4 ≤ C / L) : x ≤ root4 C L := by
  rw [← root4_pow hC] at h
  exact (pow_le_pow_iff_left₀ hx (Real.sqrt_nonneg _) (by norm_num)).1 h

/-- Sums over a circle by the numbers of its places. -/
lemma sum_val {L : ℕ} [NeZero L] (F : ℕ → ℝ) : ∑ t : ZMod L, F t.val = ∑ i ∈ range L, F i := by
  symm
  refine sum_nbij' (s := range L) (t := univ) (f := F) (g := fun t : ZMod L => F t.val) (fun i => (i : ZMod L)) (fun z => z.val) (fun _ _ => mem_univ _) (fun z _ => mem_range.2 (ZMod.val_lt z))
    (fun i hi => ZMod.val_cast_of_lt (mem_range.1 hi)) (fun z _ => ZMod.natCast_zmod_val z) fun i hi => ?_
  show F i = F ((i : ZMod L)).val
  rw [ZMod.val_cast_of_lt (mem_range.1 hi)]

section bound

variable {L : ℕ} [NeZero L] {w w' : ZMod L} {U : Site (2 * L) → Fin 4 → Q}

omit [NeZero L] in
lemma slice_le (y : Site (2 * L)) [NeZero L] : ∑ i : Fin 3, ∑ j : Fin 3, ‖curl (stp (2 * L)) U i.castSucc j.castSucc y‖ ^ 2 ≤ size (stp (2 * L)) U y ^ 2 := by
  rw [size_sq, Fin.sum_univ_castSucc (n := 3)]
  refine le_add_of_le_of_nonneg (sum_le_sum fun i _ => ?_) (sum_nonneg fun _ _ => sq_nonneg _)
  rw [Fin.sum_univ_castSucc (n := 3)]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- What is asked of the size of the curl along the path. -/
structure Good (U : Site (2 * L) → Fin 4 → Q) (t₀ : ZMod (2 * L)) (S C : ℝ) : Prop where
  small : ∀ x, seen U t₀ x ≤ root4 C L
  four : ∑ x, seen U t₀ x ^ 4 ≤ C / L
  two : ∑ x, seen U t₀ x ^ 2 ≤ L * S / 2
  one : ∑ x, size (stp (2 * L)) U (put x t₀) ^ 2 + ∑ x, size (stp (2 * L)) U (put x (t₀ - 1)) ^ 2 + ∑ x, size (stp (2 * L)) U (put x (t₀ - 2)) ^ 2 ≤ 3 * S / (2 * L)

/-- **There is a good place to cut.** -/
lemma good_cut (h : Crossed L w w' U) {S C : ℝ} (hS : en (stp (2 * L)) U ≤ S) (hC : 0 ≤ C) (h4 : ∑ x, size (stp (2 * L)) U x ^ 4 ≤ C / (L : ℝ) ^ 4) : ∃ t₀, Good U t₀ S C := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set g : (Fin 3 → ZMod (2 * L)) → ZMod (2 * L) → ℝ := fun x t => size (stp (2 * L)) U (put x t) with hg
  have g0 : ∀ x t, 0 ≤ g x t := fun x t => size_nonneg _ _ _
  have gh : ∀ x t, g x (t + (L : ZMod (2 * L))) = g x t := fun x t => size_half h x t
  have s2 : ∑ x, ∑ t, g x t ^ 2 = en (stp (2 * L)) U := by rw [← sum_size, put_sum]
  have s4 : ∑ x, ∑ t, g x t ^ 4 ≤ C / (L : ℝ) ^ 4 := by rw [← put_sum fun y => size (stp (2 * L)) U y ^ 4]; exact h4
  obtain ⟨t₀, _, ht⟩ : ∃ t₀ ∈ (univ : Finset (ZMod (2 * L))), (∑ x, g x t₀ ^ 2 + ∑ x, g x (t₀ - 1) ^ 2 + ∑ x, g x (t₀ - 2) ^ 2) ≤ 3 * S / (2 * L) := by
    refine exists_le_of_sum_le univ_nonempty ?_
    have sh : ∀ a : ZMod (2 * L), ∑ t, ∑ x, g x (t - a) ^ 2 = en (stp (2 * L)) U := fun a => by
      rw [← s2, sum_comm (s := (univ : Finset (Fin 3 → ZMod (2 * L))))]
      exact Equiv.sum_comp (Equiv.subRight a) fun t => ∑ x, g x t ^ 2
    rw [sum_add_distrib, sum_add_distrib, sh, sh, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have := sh 0
    simp only [sub_zero] at this
    rw [this]; push_cast
    have e1 : 2 * (L : ℝ) * (3 * S / (2 * L)) = 3 * S := by field_simp
    linarith
  have half4 : ∀ x, ∑ i ∈ range L, g x (t₀ + (i : ZMod (2 * L))) ^ 4 ≤ ∑ t, g x t ^ 4 := fun x => by
    have := half_circle (g := fun t => g x t ^ 4) (fun t => by simp only [gh]) t₀
    have n0 : 0 ≤ ∑ i ∈ range L, g x (t₀ + (i : ZMod (2 * L))) ^ 4 := sum_nonneg fun i _ => pow_nonneg (g0 _ _) 4
    rw [this]; linarith
  have half2 : ∀ x, 2 * ∑ i ∈ range L, g x (t₀ + (i : ZMod (2 * L))) ^ 2 = ∑ t, g x t ^ 2 := fun x => (half_circle (g := fun t => g x t ^ 2) (fun t => by simp only [gh]) t₀).symm
  have four : ∑ x, seen U t₀ x ^ 4 ≤ C / L := by
    calc ∑ x, seen U t₀ x ^ 4 ≤ ∑ x, (L : ℝ) ^ 3 * ∑ t, g x t ^ 4 := sum_le_sum fun x _ => by
          have q := pow4 (range L) (fun i => g x (t₀ + (i : ZMod (2 * L)))) fun i _ => g0 _ _
          rw [card_range] at q
          exact q.trans (mul_le_mul_of_nonneg_left (half4 x) (by positivity))
      _ = (L : ℝ) ^ 3 * ∑ x, ∑ t, g x t ^ 4 := by rw [mul_sum]
      _ ≤ (L : ℝ) ^ 3 * (C / (L : ℝ) ^ 4) := mul_le_mul_of_nonneg_left s4 (by positivity)
      _ = C / L := by field_simp
  have sn : ∀ x, 0 ≤ seen U t₀ x := fun x => sum_nonneg fun _ _ => size_nonneg _ _ _
  refine ⟨t₀, fun x => ?_, four, ?_, ht⟩
  · exact le_root4 hC (sn x) ((single_le_sum (f := fun x => seen U t₀ x ^ 4) (fun x _ => pow_nonneg (sn x) 4) (mem_univ x)).trans four)
  · calc ∑ x, seen U t₀ x ^ 2 ≤ ∑ x, (L : ℝ) * ((∑ t, g x t ^ 2) / 2) := sum_le_sum fun x _ => by
          have q := sq_sum_le_card_mul_sum_sq (s := range L) (f := fun i => g x (t₀ + (i : ZMod (2 * L))))
          rw [card_range] at q
          refine q.trans (mul_le_mul_of_nonneg_left ?_ hL.le)
          rw [← half2 x]; linarith
      _ = L * (en (stp (2 * L)) U / 2) := by rw [← s2, ← mul_sum, sum_div]
      _ ≤ L * S / 2 := by rw [mul_div_assoc]; gcongr

/-- The nearness one step on, its powers. -/
lemma wide_pow {lam : (Fin 3 → ZMod (2 * L)) → ℝ} (h0 : ∀ x, 0 ≤ lam x) :
    ∑ x, wide (st3 (2 * L)) lam x ^ 4 ≤ 256 * ∑ x, lam x ^ 4 ∧ ∑ x, wide (st3 (2 * L)) lam x ^ 2 ≤ 16 * ∑ x, lam x ^ 2 := by
  have e1 : ∀ x, wide (st3 (2 * L)) lam x = lam x + (lam (x + st3 (2 * L) 0) + lam (x + st3 (2 * L) 1) + lam (x + st3 (2 * L) 2)) := fun x => by unfold wide; rw [Fin.sum_univ_three]
  constructor
  · calc _ ≤ ∑ x, 64 * (lam x ^ 4 + (lam (x + st3 (2 * L) 0) ^ 4 + lam (x + st3 (2 * L) 1) ^ 4 + lam (x + st3 (2 * L) 2) ^ 4)) := sum_le_sum fun x _ => by rw [e1]; exact four4 _ _ _ _ (h0 _) (h0 _) (h0 _) (h0 _)
      _ = _ := by
          rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, shift_sum (fun x => lam x ^ 4), shift_sum (fun x => lam x ^ 4), shift_sum (fun x => lam x ^ 4)]; ring
  · have sq4 : ∀ a b c d : ℝ, (a + (b + c + d)) ^ 2 ≤ 4 * (a ^ 2 + (b ^ 2 + c ^ 2 + d ^ 2)) := fun a b c d => by nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (c - d)]
    calc _ ≤ ∑ x, 4 * (lam x ^ 2 + (lam (x + st3 (2 * L) 0) ^ 2 + lam (x + st3 (2 * L) 1) ^ 2 + lam (x + st3 (2 * L) 2) ^ 2)) := sum_le_sum fun x _ => by rw [e1]; exact sq4 _ _ _ _
      _ = _ := by
          rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib, shift_sum (fun x => lam x ^ 2), shift_sum (fun x => lam x ^ 2), shift_sum (fun x => lam x ^ 2)]; ring

/-- The constant of the bound. -/
def bigK (S C : ℝ) : ℝ := 4 * (66 * (915 * S + 1887436800 * C) + 10 ^ 6 * (131220 * (3 * S / 2 + 27 * 300000 ^ 2 * (19 * S / 2 + 256 * C)) + 324 * (9 * S / 2 + 81 * 300000 ^ 2 * (19 * S / 2 + 256 * C))))

/-- **A field with two crossed units and a calm curl costs at least `64π²` on the double of the block**, less a small term. -/
theorem cut_bound (h : Crossed L w w' U) (hL2 : 2 ≤ L) {S C : ℝ} (hS1 : 0 ≤ S) (hS : en (stp (2 * L)) U ≤ S) (hC : 1 ≤ C) (h4 : ∑ x, size (stp (2 * L)) U x ^ 4 ≤ C / (L : ℝ) ^ 4) (hΛ : root4 C L ≤ 1 / 1500) :
    64 * π ^ 2 - bigK S C * root4 C L ≤ en (stp (2 * L)) U := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  obtain ⟨t₀, G⟩ := good_cut h hS (by linarith) h4
  set Λ := root4 C L with hΛd
  set lam := seen U t₀ with hlam
  set c := pth U t₀ with hc
  set P := bak U t₀ L with hP
  set s := st3 (2 * L) with hs
  have hl : Loop s L c P lam Λ := pth_loop h t₀ G.small
  have hd : Deck w (c 0) P := pth_deck h t₀
  have l0 := hl.lam_nonneg s
  have Λ0 : 0 ≤ Λ := Real.sqrt_nonneg _
  have iL : 1 / (L : ℝ) ≤ Λ := by
    refine le_root4 (by linarith) (by positivity) ?_
    calc (1 / (L : ℝ)) ^ 4 ≤ (1 / (L : ℝ)) ^ 1 := pow_le_pow_of_le_one (by positivity) (by rw [div_le_one hL]; exact hL1) (by norm_num)
      _ = 1 / L := pow_one _
      _ ≤ C / L := by gcongr
  -- the first slice
  have cz : ∀ i j x, ‖curl s (c 0) i j x‖ = ‖curl (stp (2 * L)) U i.castSucc j.castSucc (put x t₀)‖ := fun i j x => by
    have := pth_curl h t₀ 0 i j x; rwa [Nat.cast_zero, add_zero] at this
  have f1 : ∀ x, first s c x ≤ size (stp (2 * L)) U (put x t₀) ^ 2 := fun x => by unfold first; simp only [cz]; exact slice_le _
  have F1 : ∑ x, first s c x ≤ 3 * S / (2 * L) := by
    have n1 : 0 ≤ ∑ x, size (stp (2 * L)) U (put x (t₀ - 1)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    have n2 : 0 ≤ ∑ x, size (stp (2 * L)) U (put x (t₀ - 2)) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    linarith [sum_le_sum fun x (_ : x ∈ univ) => f1 x, G.one]
  obtain ⟨w4, w2⟩ := wide_pow (L := L) l0
  have W4 : ∑ x, wide s lam x ^ 4 ≤ 256 * (C / L) := w4.trans (mul_le_mul_of_nonneg_left G.four (by norm_num))
  have W2 : ∑ x, wide s lam x ^ 2 ≤ 8 * L * S := (w2.trans (mul_le_mul_of_nonneg_left G.two (by norm_num))).trans_eq (by ring)
  have rest : ∑ x, (first s c x + wide s lam x ^ 4 + wide s lam x ^ 2 / (L : ℝ) ^ 2) ≤ (19 * S / 2 + 256 * C) / L := by
    rw [sum_add_distrib, sum_add_distrib, ← sum_div]
    have e1 : (∑ x, wide s lam x ^ 2) / (L : ℝ) ^ 2 ≤ 8 * S / L := by
      calc _ ≤ 8 * L * S / (L : ℝ) ^ 2 := by gcongr
        _ = _ := by field_simp
    calc _ ≤ 3 * S / (2 * L) + 256 * (C / L) + 8 * S / L := add_le_add (add_le_add F1 W4) e1
      _ = _ := by field_simp; ring
  -- the cost of the path
  have sz : ∀ z : (Fin 3 → ZMod (2 * L)) × ZMod L, size (stT s L) (fld c P) z ^ 2 = size (stp (2 * L)) U (put z.1 (t₀ + (z.2.val : ZMod (2 * L)))) ^ 2 := pth_size h t₀ G.small
  have costP : ∑ z : (Fin 3 → ZMod (2 * L)) × ZMod L, size (stT s L) (fld c P) z ^ 2 = en (stp (2 * L)) U / 2 := by
    simp only [sz]
    rw [Fintype.sum_prod_type]
    have : ∀ x, ∑ t : ZMod L, size (stp (2 * L)) U (put x (t₀ + (t.val : ZMod (2 * L)))) ^ 2 = (∑ t, size (stp (2 * L)) U (put x t) ^ 2) / 2 := fun x => by
      rw [sum_val fun i => size (stp (2 * L)) U (put x (t₀ + (i : ZMod (2 * L)))) ^ 2, half_circle (g := fun t => size (stp (2 * L)) U (put x t) ^ 2) (fun t => by simp only [size_half h]) t₀]; ring
    simp only [this]
    rw [← sum_div, ← put_sum fun y => size (stp (2 * L)) U y ^ 2, sum_size]
  have flat : ∀ F : (Fin 3 → ZMod (2 * L)) → ℝ, ∑ z : (Fin 3 → ZMod (2 * L)) × ZMod L, F z.1 = L * ∑ x, F x := fun F => by
    rw [Fintype.sum_prod_type]; simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul]; rw [mul_sum]
  have R1 : ∑ z : (Fin 3 → ZMod (2 * L)) × ZMod L, reg s 300000 c P lam z ≤ 3 * S / 2 + 27 * 300000 ^ 2 * (19 * S / 2 + 256 * C) := by
    unfold reg
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, costP, flat fun x => first s c x + wide s lam x ^ 4 + wide s lam x ^ 2 / (L : ℝ) ^ 2]
    have e1 : (L : ℝ) * ∑ x, (first s c x + wide s lam x ^ 4 + wide s lam x ^ 2 / (L : ℝ) ^ 2) ≤ 19 * S / 2 + 256 * C := by
      calc _ ≤ (L : ℝ) * ((19 * S / 2 + 256 * C) / L) := mul_le_mul_of_nonneg_left rest hL.le
        _ = _ := by field_simp
    linarith
  -- the three slices at the cut
  have v1 : ((-1 : ZMod L)).val = L - 1 := by
    have : (-1 : ZMod L) = ((L - 1 : ℕ) : ZMod L) := by rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have v2 : ((-2 : ZMod L)).val = L - 2 := by
    have : (-2 : ZMod L) = ((L - 2 : ℕ) : ZMod L) := by rw [Nat.cast_sub hL2, ZMod.natCast_self]; simp
    rw [this, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have R2 : seam (L := L) (reg s 300000 c P lam) ≤ (9 * S / 2 + 81 * 300000 ^ 2 * (19 * S / 2 + 256 * C)) / L := by
    have e0 : ∀ x, size (stT s L) (fld c P) (x, 0) ^ 2 = size (stp (2 * L)) U (put x t₀) ^ 2 := fun x => by rw [sz]; simp
    have e1 : ∀ x, size (stT s L) (fld c P) (x, -1) ^ 2 = size (stp (2 * L)) U (put x (t₀ - 1)) ^ 2 := fun x => by
      rw [sz, ← size_half h x (t₀ - 1)]; congr 3
      show t₀ + (((-1 : ZMod L)).val : ZMod (2 * L)) = _; rw [v1, Nat.cast_sub (by omega)]; push_cast; ring
    have e2 : ∀ x, size (stT s L) (fld c P) (x, -2) ^ 2 = size (stp (2 * L)) U (put x (t₀ - 2)) ^ 2 := fun x => by
      rw [sz, ← size_half h x (t₀ - 2)]; congr 3
      show t₀ + (((-2 : ZMod L)).val : ZMod (2 * L)) = _; rw [v2, Nat.cast_sub hL2]; push_cast; ring
    have each : ∀ τ : ZMod L, ∑ x, reg s 300000 c P lam (x, τ) = 3 * ∑ x, size (stT s L) (fld c P) (x, τ) ^ 2 + 27 * 300000 ^ 2 * ∑ x, (first s c x + wide s lam x ^ 4 + wide s lam x ^ 2 / (L : ℝ) ^ 2) := fun τ => by
      unfold reg; rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    unfold seam
    rw [each, each, each]
    simp only [e0, e1, e2]
    calc _ = 3 * (∑ x, size (stp (2 * L)) U (put x t₀) ^ 2 + ∑ x, size (stp (2 * L)) U (put x (t₀ - 1)) ^ 2 + ∑ x, size (stp (2 * L)) U (put x (t₀ - 2)) ^ 2) + 81 * 300000 ^ 2 * ∑ x, (first s c x + wide s lam x ^ 4 + wide s lam x ^ 2 / (L : ℝ) ^ 2) := by ring
      _ ≤ 3 * (3 * S / (2 * L)) + 81 * 300000 ^ 2 * ((19 * S / 2 + 256 * C) / L) := add_le_add (mul_le_mul_of_nonneg_left G.one (by norm_num)) (mul_le_mul_of_nonneg_left rest (by norm_num))
      _ = _ := by field_simp; ring
  -- the straight slice
  have gΛ : ∀ y, size (stp (2 * L)) U y ≤ Λ := fun y => by
    refine le_root4 (by linarith) (size_nonneg _ _ _) (((single_le_sum (f := fun y => size (stp (2 * L)) U y ^ 4) (fun y _ => pow_nonneg (size_nonneg _ _ _) 4) (mem_univ y)).trans h4).trans ?_)
    refine div_le_div_of_nonneg_left (by linarith) hL ?_
    calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have wΛ : ∀ x, wide s lam x ≤ 4 * Λ := fun x => by
    unfold wide; rw [Fin.sum_univ_three]
    linarith [hl.small x, hl.small (x + s 0), hl.small (x + s 1), hl.small (x + s 2)]
  have sc : ∀ i j x, ‖curl s (str s (c 0) P) i j x‖ ≤ 12 * Λ := fun i j x => by
    have q1 := str_curl s hl hΛ i j x
    have q2 : ‖curl s (c 0) i j x‖ ≤ Λ := by rw [cz]; exact (curl_le_size _ U _ _ _).trans (gΛ _)
    have q3 : wide s lam x ^ 2 ≤ (4 * Λ) ^ 2 := pow_le_pow_left₀ (wide_nonneg s l0 x) (wΛ x) 2
    nlinarith
  have R3 : allb (L := L) c P ≤ 915 * S + 1887436800 * C := by
    unfold allb
    rw [flat fun x => ∑ a, ∑ b, bndy c P x a b ^ 2]
    have q : ∀ x, ∑ a, ∑ b, bndy c P x a b ^ 2 ≤ 512 * first s c x + 7372800 * wide s lam x ^ 4 + 294 * (lam x ^ 2 / (L : ℝ) ^ 2) := fun x => by
      have e1 : ∑ a, ∑ b, bndy c P x a b ^ 2 = ∑ i : Fin 3, ∑ j : Fin 3, (2 * ‖curl s (str s (c 0) P) i j x‖) ^ 2 + 2 * ∑ i : Fin 3, (|fall s P x i| / L) ^ 2 := by
        rw [Fin.sum_univ_castSucc (n := 3)]
        simp only [Fin.sum_univ_castSucc (n := 3) (f := fun b => bndy c P x _ b ^ 2)]
        unfold bndy
        simp only [Fin.snoc_castSucc, Fin.snoc_last, sum_add_distrib]
        ring
      rw [e1]
      have e2 : ∀ i j : Fin 3, (2 * ‖curl s (str s (c 0) P) i j x‖) ^ 2 ≤ 512 * ‖curl s (c 0) i j x‖ ^ 2 + 819200 * wide s lam x ^ 4 := fun i j => by
        have q1 := str_curl s hl hΛ i j x
        have q2 : ‖curl s (str s (c 0) P) i j x‖ ^ 2 ≤ (8 * ‖curl s (c 0) i j x‖ + 320 * wide s lam x ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) q1 2
        nlinarith [sq_nonneg (8 * ‖curl s (c 0) i j x‖ - 320 * wide s lam x ^ 2)]
      have e3 : ∀ i : Fin 3, (|fall s P x i| / L) ^ 2 ≤ 49 * (lam x ^ 2 / (L : ℝ) ^ 2) := fun i => by
        rw [div_pow]
        have q1 : |fall s P x i| ^ 2 ≤ (7 * lam x) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (fall_le s hl x i) 2
        calc _ ≤ (7 * lam x) ^ 2 / (L : ℝ) ^ 2 := by gcongr
          _ = _ := by ring
      have t1 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) => sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin 3))) => e2 i j
      have t2 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 3))) => e3 i
      simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at t1 t2
      have t3 : ∑ i, ∑ j, ‖curl s (c 0) i j x‖ ^ 2 = first s c x := rfl
      rw [t3] at t1
      push_cast at t1 t2
      linarith
    have q1 := sum_le_sum fun x (_ : x ∈ univ) => q x
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← sum_div] at q1
    have q2 : (∑ x, lam x ^ 2) / (L : ℝ) ^ 2 ≤ S / (2 * L) := by
      calc _ ≤ L * S / 2 / (L : ℝ) ^ 2 := by gcongr; exact G.two
        _ = _ := by field_simp
    calc _ ≤ (L : ℝ) * (512 * (3 * S / (2 * L)) + 7372800 * (256 * (C / L)) + 294 * (S / (2 * L))) := mul_le_mul_of_nonneg_left (q1.trans (by gcongr)) hL.le
      _ = _ := by field_simp; ring
  have t1 := loop_charge s hl hΛ
  have t2 := tally hl hΛ hd (ς := 12 * Λ) (by linarith) sc (by linarith)
  have t3 : |charge (stT s L) (fld c P)| ≤ en (stp (2 * L)) U / 4 := by
    have hu : ∀ (z : (Fin 3 → ZMod (2 * L)) × ZMod L) (μ : Fin 4), ‖fld c P z μ‖ = 1 := fun z μ => by
      cases μ using Fin.lastCases with
      | last => rw [fld_time]; split_ifs; exacts [hl.pu _, norm_one]
      | cast k => rw [fld_space]; exact hl.cu _ _ _
    refine (charge_le (stT s L) hu).trans_eq ?_
    rw [← sum_size, costP]; ring
  have t4 : |charge (stT s L) (wfl c P)| ≤ |charge (stT s L) (fld c P)| + |charge (stT s L) (wfl c P) - charge (stT s L) (fld c P)| := by
    have := abs_add_le (charge (stT s L) (fld c P)) (charge (stT s L) (wfl c P) - charge (stT s L) (fld c P))
    rwa [add_sub_cancel] at this
  set R₁ := 3 * S / 2 + 27 * 300000 ^ 2 * (19 * S / 2 + 256 * C) with hR₁
  set R₂ := 9 * S / 2 + 81 * 300000 ^ 2 * (19 * S / 2 + 256 * C) with hR₂
  set R₃ := 915 * S + 1887436800 * C with hR₃
  have R₂0 : 0 ≤ R₂ := by positivity
  have u1 : 243 * (540 * Λ) * ∑ z : (Fin 3 → ZMod (2 * L)) × ZMod L, reg s 300000 c P lam z ≤ 243 * (540 * Λ) * R₁ := mul_le_mul_of_nonneg_left R1 (by positivity)
  have u2 : seam (L := L) (reg s 300000 c P lam) ≤ R₂ * Λ := by
    refine R2.trans ?_
    calc R₂ / L = R₂ * (1 / L) := by ring
      _ ≤ R₂ * Λ := mul_le_mul_of_nonneg_left iL R₂0
  have u3 : 11 / 2 * (12 * Λ) * allb (L := L) c P ≤ 11 / 2 * (12 * Λ) * R₃ := mul_le_mul_of_nonneg_left R3 (by positivity)
  have t1' : |charge (stT s L) (wfl c P) - charge (stT s L) (fld c P)| ≤ 10 ^ 6 * (243 * (540 * Λ) * R₁ + 324 * (R₂ * Λ)) := t1.trans (by gcongr)
  have bk : bigK S C = 4 * (66 * R₃ + 10 ^ 6 * (131220 * R₁ + 324 * R₂)) := rfl
  rw [bk]
  linarith

end bound

end RH.ClogLimit

end

#print axioms RH.ClogLimit.pth_loop
#print axioms RH.ClogLimit.pth_deck
#print axioms RH.ClogLimit.pth_size
#print axioms RH.ClogLimit.cut_bound
