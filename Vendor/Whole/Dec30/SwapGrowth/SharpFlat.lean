import Vendor.Whole.Dec29.TwistedTorus.NearFlat

/-!
# A field with a small action is near a flat one, with the constant the square of the side

Tom, 2026-12-30: "Widen the window: Push the proved boxes from β^(1/66) up towards β^(1/4), where gain can start".

`RH.TwistedTorus.coercive` walks from a link to the tree one face at a time and charges every step the largest opening of a face, so the distance squared from the flat field is at most `C m⁴` times the action. The faces of one walk are
different faces, and the action is the sum of the squares of all of them. By Cauchy–Schwarz a walk over `n` different faces costs `√n` times the root of the action, not `n` times. The longest walks sweep a square, `m²` faces.

* `op_cs`: the openings of different faces add to at most the root of their number times `√(2 S)`.
* **`hub_near`**: the links across a wall are within `28 m √(2S)` of one of them (`near_hub` has `28 m² √(2S)`).
* `hub_small2`: the four holonomies have action at most `76832 m² S`.
* **`coercive2`**: `|u − 1|² ≤ C m² (S + G₁)`, with `C` that does not depend on the box.

**Triviality check.** The walk, the tree and the lattice of one site are `NearFlat.lean`'s. New is that the faces of the walks across a square are all different (`path_sum`), which gives two powers of the side.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SwapGrowth

open Real StatementsV3 MeasureTheory RH.TransferOperator RH.OneBox RH.ToricCode RH.TwistedTorus
open scoped Quaternion

variable {t a l : ℕ} [NeZero t] [NeZero a] [NeZero l]

/-! ## Different faces -/

/-- The opening of a face. -/
def op (u : Lk (BX t a l)) (x : BX t a l) (μ ν : Fin 4) : ℝ := ‖(bg t a l).opn (Bg.quL u) x μ ν‖

theorem op_nonneg (u : Lk (BX t a l)) (x : BX t a l) (μ ν : Fin 4) : 0 ≤ op u x μ ν := norm_nonneg _

theorem op_all (u : Lk (BX t a l)) {μ ν : Fin 4} (h : μ ≠ ν) : ∑ x, op u x μ ν ^ 2 ≤ 2 * (bg t a l).act u := by
  have key : ∀ {μ ν : Fin 4}, μ < ν → ∑ x, op u x μ ν ^ 2 ≤ 2 * (bg t a l).act u := fun {μ ν} h => by
    rw [Bg.act_eq_sq]
    have h1 : ∑ x, op u x μ ν ^ 2 ≤ ∑ x : BX t a l, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), ‖(bg t a l).opn (Bg.quL u) x μ ν‖ ^ 2 := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 := Finset.single_le_sum (f := fun ν => ‖(bg t a l).opn (Bg.quL u) x μ ν‖ ^ 2) (fun _ _ => sq_nonneg _) (show ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν) by simp [h])
      have h2 := Finset.single_le_sum (f := fun μ => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), ‖(bg t a l).opn (Bg.quL u) x μ ν‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
      exact h1.trans h2
    linarith
  rcases lt_or_gt_of_ne h with h | h
  · exact key h
  · have e : ∀ x, op u x μ ν = op u x ν μ := fun x => by unfold op; rw [opn_swap, norm_neg]
    simp only [e]; exact key h

/-- **The openings of different faces**: their sum is at most the root of their number times `√(2S)`. -/
theorem op_cs (u : Lk (BX t a l)) {ι : Type*} (T : Finset ι) (g : ι → BX t a l) (hg : Set.InjOn g T) {μ ν : Fin 4} (h : μ ≠ ν) {k : ℝ} (hk : 0 ≤ k) (hT : (T.card : ℝ) ≤ k ^ 2) :
    ∑ i ∈ T, op u (g i) μ ν ≤ k * √(2 * (bg t a l).act u) := by
  classical
  have hS := (bg t a l).act_nonneg u
  have h1 : ∑ i ∈ T, op u (g i) μ ν ^ 2 ≤ 2 * (bg t a l).act u := by
    rw [← Finset.sum_image (f := fun x => op u x μ ν ^ 2) hg]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _).trans (op_all u h)
  have h2 := sq_sum_le_card_mul_sum_sq (s := T) (f := fun i => op u (g i) μ ν)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  exact h2.trans (mul_le_mul hT h1 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))

/-! ## Down one direction, face by face -/

/-- One step along `μ`, with the two links along `μ` apart. -/
theorem move2 {u : Lk (BX t a l)} {x : BX t a l} {μ ν : Fin 4} (hw : ¬ wall μ x) {p q : ℝ} (h1 : ‖qu (u x μ) - 1‖ ≤ p) (h2 : ‖qu (u (shf t a l ν x) μ) - 1‖ ≤ q) :
    ‖qu (u (shf t a l μ x) ν) - qu (u x ν)‖ ≤ op u x μ ν + (p + q) := by
  set A := qu (u x μ) with hA
  set B := qu (u (shf t a l μ x) ν) with hB
  set C := qu (u x ν) with hC
  set D := (bg t a l).Tq ν (fun y => Bg.quL u y μ) x with hD
  have e1 : (bg t a l).opn (Bg.quL u) x μ ν = A * B - C * D := by
    show A * (bg t a l).Tq μ (fun y => Bg.quL u y ν) x - C * D = _
    rw [Tq_off _ hw]; rfl
  have e2 : ‖D - 1‖ ≤ q := by
    have h := Tq_dist (fun y => Bg.quL u y μ) (fun _ => 1) x ν
    rw [Tq_one] at h
    rw [h]; exact h2
  have e3 : B - C = (A * B - C * D) - (A - 1) * B + C * (D - 1) := by noncomm_ring
  have n1 : ‖(A - 1) * B‖ ≤ p := by rw [norm_mul, hB, norm_qu, mul_one]; exact h1
  have n2 : ‖C * (D - 1)‖ ≤ q := by rw [norm_mul, hC, norm_qu, one_mul]; exact e2
  unfold op
  rw [e3, e1]
  calc _ ≤ ‖A * B - C * D‖ + ‖(A - 1) * B‖ + ‖C * (D - 1)‖ := (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ ≤ _ := by linarith

/-- The site of the line of `x` along `μ` with the coordinate `i`. -/
def ln (x : BX t a l) (μ : Fin 4) (i : ℕ) : BX t a l := pt (Function.update (crd x) μ i)

theorem crd_ln {x : BX t a l} {μ : Fin 4} {i : ℕ} (h : i ≤ crd x μ) : crd (ln x μ i) = Function.update (crd x) μ i := crd_pt (upd_lt (h.trans_lt (crd_lt x μ)))

/-- **Down the direction `μ`**: the sum of the faces on the way, and of the links along `μ` on their sides. -/
theorem down {u : Lk (BX t a l)} {μ ν : Fin 4} (hμν : μ ≠ ν) (p q : BX t a l → ℝ) (n : ℕ) :
    ∀ x : BX t a l, crd x μ = n → (∀ y, (∀ κ, κ ≠ μ → crd y κ = crd x κ) → ¬ wall μ y → ‖qu (u y μ) - 1‖ ≤ p y ∧ ‖qu (u (shf t a l ν y) μ) - 1‖ ≤ q y) →
      ‖qu (u x ν) - qu (u (zr μ x) ν)‖ ≤ ∑ i ∈ Finset.range n, (op u (ln x μ i) μ ν + (p (ln x μ i) + q (ln x μ i))) := by
  induction n with
  | zero =>
    intro x hx _
    have : zr μ x = x := crd_injective (by rw [crd_zr, ← hx, Function.update_eq_self])
    rw [this, sub_self, norm_zero, Finset.range_zero, Finset.sum_empty]
  | succ n ih =>
    intro x hx hp
    set y : BX t a l := ln x μ n with hy
    have cy : crd y = Function.update (crd x) μ n := crd_ln (by omega)
    have hl := crd_lt x μ
    have hyw : ¬ wall μ y := by unfold wall; rw [cy, Function.update_self]; omega
    have hyx : shf t a l μ y = x := crd_injective (by rw [crd_off hyw, cy, Function.update_self, Function.update_idem, ← hx, Function.update_eq_self])
    have cκ : ∀ κ, κ ≠ μ → crd y κ = crd x κ := fun κ hκ => by rw [cy, Function.update_of_ne hκ]
    have hz : zr μ y = zr μ x := crd_injective (by rw [crd_zr, crd_zr, cy, Function.update_idem])
    have hline : ∀ i, ln y μ i = ln x μ i := fun i => by unfold ln; rw [cy, Function.update_idem]
    have h1 := ih y (by rw [cy, Function.update_self]) fun z hz hw => hp z (fun κ hκ => (hz κ hκ).trans (cκ κ hκ)) hw
    simp only [hline] at h1
    obtain ⟨p1, p2⟩ := hp y cκ hyw
    have h2 := move2 (ν := ν) hyw p1 p2
    rw [hyx] at h2
    rw [hz] at h1
    rw [Finset.sum_range_succ]
    calc _ ≤ ‖qu (u x ν) - qu (u y ν)‖ + ‖qu (u y ν) - qu (u (zr μ x) ν)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := by linarith

/-! ## The links inside the walls -/

/-- A direction from its number. -/
def dr (k : ℕ) : Fin 4 := Fin.ofNat 4 k

theorem dr_eq {k : ℕ} (hk : k < 4) : dr k = ⟨k, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)

/-- The faces on the way from the link `(x, ν)` to the tree. -/
def pth (u : Lk (BX t a l)) (x : BX t a l) (ν : Fin 4) : ℝ := ∑ k ∈ Finset.range ν, ∑ i ∈ Finset.range (crd x (dr k)), op u (ln (zk k x) (dr k) i) (dr k) ν

variable {u : Lk (BX t a l)} {m : ℕ}

/-- **A link that does not cross a wall is as near `1` as the faces on its way to the tree allow.** -/
theorem one_sum (hu : ∀ x μ, tr x μ → u x μ = 1) {ν : Fin 4} {x : BX t a l} (hw : ¬ wall ν x) : ‖qu (u x ν) - 1‖ ≤ pth u x ν := by
  have key : ∀ k : ℕ, k ≤ ν → ‖qu (u x ν) - qu (u (zk k x) ν)‖ ≤ ∑ k ∈ Finset.range k, ∑ i ∈ Finset.range (crd x (dr k)), op u (ln (zk k x) (dr k) i) (dr k) ν := fun k => by
    induction k with
    | zero =>
      intro _
      have : zk 0 x = x := crd_injective (by rw [crd_zk]; funext κ; simp)
      rw [this, sub_self, norm_zero, Finset.range_zero, Finset.sum_empty]
    | succ k ih =>
      intro hk
      have hk4 : k < 4 := by have := ν.2; omega
      have h1 := ih (by omega)
      set y := zk k x
      have hne : (⟨k, hk4⟩ : Fin 4) ≠ ν := fun h => by rw [← h] at hk; simp at hk
      have h2 := down (u := u) hne (fun _ => 0) (fun _ => 0) (crd y ⟨k, hk4⟩) y rfl fun z hz hw => by
        have low : ∀ κ : Fin 4, κ < ⟨k, hk4⟩ → crd z κ = 0 := fun κ hκ => by rw [hz κ hκ.ne, crd_zk]; exact if_pos hκ
        have t1 : tr z ⟨k, hk4⟩ := ⟨hw, low⟩
        have t2 : tr (shf t a l ν z) ⟨k, hk4⟩ := ⟨fun h => hw ((wall_ne hne z).1 h), fun κ hκ => by
          rw [crd_ne (fun h => by rw [h] at hκ; have h3 : (ν : ℕ) < k := hκ; omega) z]; exact low κ hκ⟩
        rw [hu _ _ t1, hu _ _ t2, qu_one, sub_self, norm_zero]
        exact ⟨le_rfl, le_rfl⟩
      rw [← zk_succ hk4 x] at h2
      simp only [add_zero] at h2
      have hc : crd y ⟨k, hk4⟩ = crd x ⟨k, hk4⟩ := by rw [crd_zk]; exact if_neg (lt_irrefl k)
      rw [hc] at h2
      rw [Finset.sum_range_succ, dr_eq hk4]
      calc _ ≤ ‖qu (u x ν) - qu (u y ν)‖ + ‖qu (u y ν) - qu (u (zk (k + 1) x) ν)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add h1 h2
  have h := key ν le_rfl
  have ht : tr (zk ν x) ν := ⟨fun h1 => hw (by unfold wall at h1 ⊢; rw [crd_zk] at h1; simpa using h1), fun κ hκ => by rw [crd_zk]; exact if_pos hκ⟩
  rwa [hu _ _ ht, qu_one] at h

/-- **The faces on the ways of a line of links are all different**: `n ≤ m` links along `μ`, one for each value of the coordinate `μ`, have ways that together cost `3m √(2S)`. -/
theorem path_sum (hm : ∀ μ, side t a l μ ≤ m) (u : Lk (BX t a l)) (μ : Fin 4) {n : ℕ} (hn : n ≤ m) (g : ℕ → BX t a l) (hg : ∀ i, i < n → crd (g i) μ = i) :
    ∑ i ∈ Finset.range n, pth u (g i) μ ≤ 3 * (m * √(2 * (bg t a l).act u)) := by
  unfold pth
  rw [Finset.sum_comm]
  have h0 : 0 ≤ (m : ℝ) * √(2 * (bg t a l).act u) := by positivity
  have h1 : ∀ k ∈ Finset.range (μ : ℕ), ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range (crd (g i) (dr k)), op u (ln (zk k (g i)) (dr k) j) (dr k) μ ≤ m * √(2 * (bg t a l).act u) := fun k hk => by
    have hkμ : k < μ := Finset.mem_range.1 hk
    have hk4 : k < 4 := by have := μ.2; omega
    have hne : dr k ≠ μ := fun h => by rw [dr_eq hk4] at h; rw [← h] at hkμ; exact lt_irrefl _ hkμ
    rw [Finset.sum_sigma']
    have hc : ∀ p ∈ (Finset.range n).sigma fun i => Finset.range (crd (g i) (dr k)), crd (ln (zk k (g p.1)) (dr k) p.2) μ = p.1 ∧ crd (ln (zk k (g p.1)) (dr k) p.2) (dr k) = p.2 := fun p hp => by
      obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hp
      have h1 := Finset.mem_range.1 h1
      have h2 := Finset.mem_range.1 h2
      have e : crd (zk k (g p.1)) (dr k) = crd (g p.1) (dr k) := by rw [crd_zk, dr_eq hk4]; exact if_neg (lt_irrefl k)
      rw [crd_ln (by rw [e]; exact h2.le)]
      refine ⟨?_, Function.update_self _ _ _⟩
      rw [Function.update_of_ne hne.symm, crd_zk]
      show (if (μ : ℕ) < k then 0 else crd (g p.1) μ) = _
      rw [if_neg (by omega), hg _ h1]
    refine op_cs u _ (fun p : (_ : ℕ) × ℕ => ln (zk k (g p.1)) (dr k) p.2) (fun p hp q hq h => ?_) hne (Nat.cast_nonneg m) ?_
    · have a1 := hc p hp
      have a2 := hc q hq
      simp only at h
      rw [h] at a1
      exact Sigma.ext (a1.1.symm.trans a2.1) (heq_of_eq (a1.2.symm.trans a2.2))
    · rw [Finset.card_sigma]
      have : ∑ i ∈ Finset.range n, (Finset.range (crd (g i) (dr k))).card ≤ m ^ 2 := by
        refine (Finset.sum_le_card_nsmul _ _ m fun i _ => ?_).trans ?_
        · rw [Finset.card_range]; exact (crd_lt _ _).le.trans (hm _)
        · rw [Finset.card_range, smul_eq_mul, sq]; exact Nat.mul_le_mul_right m hn
      exact_mod_cast this
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [Finset.card_range, nsmul_eq_mul]
  have h4 : (μ : ℕ) ≤ 3 := by have := μ.2; omega
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h4) h0

theorem pth_le (hm : ∀ μ, side t a l μ ≤ m) (u : Lk (BX t a l)) (x : BX t a l) (μ : Fin 4) : pth u x μ ≤ 3 * (m * √(2 * (bg t a l).act u)) := by
  have hnn : ∀ y, 0 ≤ pth u y μ := fun y => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => op_nonneg _ _ _ _
  have h := path_sum hm u μ (n := crd x μ + 1) ((crd_lt x μ).trans_le (hm μ)) (fun i => ln x μ i) fun i hi => by rw [crd_ln (by omega), Function.update_self]
  refine le_trans ?_ h
  have := Finset.single_le_sum (f := fun i => pth u (ln x μ i) μ) (fun i _ => hnn _) (Finset.self_mem_range_succ (crd x μ))
  have e : ln x μ (crd x μ) = x := crd_injective (by rw [crd_ln le_rfl, Function.update_eq_self])
  simpa only [e] using this

/-! ## The links across the walls -/

/-- **All the links across one wall are near one of them**, by the root of the action times the side. -/
theorem hub_near (hu : ∀ x μ, tr x μ → u x μ = 1) (hm : ∀ μ, side t a l μ ≤ m) {ν : Fin 4} {x : BX t a l} (hw : wall ν x) : ‖qu (u x ν) - qu (u (bs ν) ν)‖ ≤ 28 * (m * √(2 * (bg t a l).act u)) := by
  have hm1 := m_pos hm
  set δ := √(2 * (bg t a l).act u) with hδ
  have hδ0 : 0 ≤ δ := sqrt_nonneg _
  have key : ∀ k : ℕ, k ≤ 4 → ‖qu (u x ν) - qu (u (wk ν k x) ν)‖ ≤ k * (7 * (m * δ)) := fun k => by
    induction k with
    | zero =>
      intro _
      have : wk ν 0 x = x := crd_injective (by rw [crd_wk]; funext κ; simp)
      rw [this, sub_self, norm_zero, Nat.cast_zero, zero_mul]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hstep : 0 ≤ 7 * ((m : ℝ) * δ) := by positivity
      by_cases hkν : k = ν
      · rw [wk_skip hkν]; push_cast; linarith
      · have hk4 : k < 4 := by omega
        have hne : (⟨k, hk4⟩ : Fin 4) ≠ ν := fun h => hkν (by rw [← h])
        set y := wk ν k x
        set μ : Fin 4 := ⟨k, hk4⟩ with hμ
        have h2 := down (u := u) hne (fun z => pth u z μ) (fun z => pth u (shf t a l ν z) μ) (crd y μ) y rfl fun z _ hz =>
          ⟨one_sum hu hz, one_sum hu fun h => hz ((wall_ne hne z).1 h)⟩
        rw [← wk_succ hk4 hne x] at h2
        have hn : crd y μ ≤ m := (crd_lt y _).le.trans (hm _)
        have hln : ∀ i, i < crd y μ → crd (ln y μ i) μ = i := fun i hi => by rw [crd_ln hi.le, Function.update_self]
        have s1 : ∑ i ∈ Finset.range (crd y μ), op u (ln y μ i) μ ν ≤ m * δ := by
          refine op_cs u _ _ (fun i hi j hj h => ?_) hne (Nat.cast_nonneg m) ?_
          · rw [← hln i (Finset.mem_range.1 hi), ← hln j (Finset.mem_range.1 hj)]; exact congrArg (fun z => crd z μ) h
          · rw [Finset.card_range]
            have : (crd y μ : ℝ) ≤ m := by exact_mod_cast hn
            nlinarith
        have s2 := path_sum hm u μ hn (fun i => ln y μ i) hln
        have s3 := path_sum hm u μ hn (fun i => shf t a l ν (ln y μ i)) fun i hi => by rw [crd_ne hne]; exact hln i hi
        have h3 : ‖qu (u y ν) - qu (u (wk ν (k + 1) x) ν)‖ ≤ 7 * (m * δ) := by
          refine h2.trans ?_
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          linarith
        calc _ ≤ ‖qu (u x ν) - qu (u y ν)‖ + ‖qu (u y ν) - qu (u (wk ν (k + 1) x) ν)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ k * (7 * (m * δ)) + 7 * (m * δ) := add_le_add h1 h3
          _ = _ := by push_cast; ring
  have h := key 4 le_rfl
  have hb : wk ν 4 x = bs ν := crd_injective (by
    rw [crd_wk, crd_bs]
    funext κ
    by_cases hκ : κ = ν
    · subst hκ; have h1 : crd x κ + 1 = side t a l κ := hw; simp; omega
    · rw [if_pos ⟨κ.2, hκ⟩, if_neg hκ])
  rw [hb] at h
  refine h.trans (le_of_eq ?_)
  push_cast; ring

/-! ## The four holonomies -/

/-- **The faces at the corner are those of the four holonomies.** -/
theorem corner2 (hu : ∀ x μ, tr x μ → u x μ = 1) (hm : ∀ μ, side t a l μ ≤ m) {μ ν : Fin 4} (hμν : μ ≠ ν) (x₁ : X₁) :
    ‖B₁.opn (Bg.quL (hub u)) x₁ μ ν‖ ≤ 113 * (m * √(2 * (bg t a l).act u)) := by
  set δ := √(2 * (bg t a l).act u) with hδ
  have hδ0 : 0 ≤ δ := sqrt_nonneg _
  have half : ∀ {μ ν : Fin 4}, μ ≠ ν → ‖Bg.quL (hub u) x₁ μ * B₁.Tq μ (fun y => Bg.quL (hub u) y ν) x₁ - Bg.quL u top μ * (bg t a l).Tq μ (fun y => Bg.quL u y ν) top‖ ≤ 56 * (m * δ) := fun {μ ν} h => by
    have e : B₁.Tq μ (fun y => Bg.quL (hub u) y ν) x₁ = qu (turnW μ) * qu (u (bs ν) ν) * star (qu (turnW μ)) := by
      show qu (bW μ x₁) * _ * star (qu (bW μ x₁)) = _
      rw [bW_on (wall₁ μ x₁)]; rfl
    have e' : (bg t a l).Tq μ (fun y => Bg.quL u y ν) top = qu (turnW μ) * qu (u (shf t a l μ top) ν) * star (qu (turnW μ)) := by
      show qu (bW μ top) * _ * star (qu (bW μ top)) = _
      rw [bW_on (wall_top μ)]; rfl
    have a1 : ‖Bg.quL (hub u) x₁ μ - Bg.quL u top μ‖ ≤ 28 * (m * δ) := by rw [norm_sub_rev]; exact hub_near hu hm (wall_top μ)
    have a2 : ‖B₁.Tq μ (fun y => Bg.quL (hub u) y ν) x₁ - (bg t a l).Tq μ (fun y => Bg.quL u y ν) top‖ ≤ 28 * (m * δ) := by
      rw [e, e', turn_iso, norm_sub_rev]
      exact hub_near hu hm ((wall_ne h.symm _).2 (wall_top ν))
    exact (prod_dist (norm_Tq (hub u) x₁ μ ν) (norm_qu _)).trans ((add_le_add a1 a2).trans (le_of_eq (by ring)))
  have h1 := half hμν
  have h2 := half hμν.symm
  have e : B₁.opn (Bg.quL (hub u)) x₁ μ ν = (bg t a l).opn (Bg.quL u) top μ ν + ((Bg.quL (hub u) x₁ μ * B₁.Tq μ (fun y => Bg.quL (hub u) y ν) x₁ - Bg.quL u top μ * (bg t a l).Tq μ (fun y => Bg.quL u y ν) top) -
      (Bg.quL (hub u) x₁ ν * B₁.Tq ν (fun y => Bg.quL (hub u) y μ) x₁ - Bg.quL u top ν * (bg t a l).Tq ν (fun y => Bg.quL u y μ) top)) := by
    unfold Bg.opn; abel
  have h3 : ‖(bg t a l).opn (Bg.quL u) top μ ν‖ ≤ m * δ := (le_sqrt_of_sq_le (face_le u top hμν)).trans (le_mul_of_one_le_left hδ0 (m_pos hm))
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add h3 ((norm_sub_le _ _).trans (add_le_add h1 h2))).trans (le_of_eq (by ring)))

/-- **The four holonomies of a field of small action are nearly flat**, with the square of the side. -/
theorem hub_small2 (hu : ∀ x μ, tr x μ → u x μ = 1) (hm : ∀ μ, side t a l μ ≤ m) : B₁.act (hub u) ≤ 76832 * m ^ 2 * (bg t a l).act u := by
  have h0 := (bg t a l).act_nonneg u
  have hsq : √(2 * (bg t a l).act u) ^ 2 = 2 * (bg t a l).act u := sq_sqrt (by positivity)
  have h1 : B₁.act (hub u) ≤ 6 * (6402 * (m ^ 2 * √(2 * (bg t a l).act u) ^ 2)) := by
    refine six (fun x μ ν => plaq 2 (B₁.face (hub u) x μ ν)) fun x₁ μ ν h => ?_
    rw [Bg.plaq_face]
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (corner2 hu hm h.ne x₁) 2
    nlinarith [sq_nonneg ((m : ℝ) * √(2 * (bg t a l).act u))]
  rw [hsq] at h1
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 2) h0]

/-- **The action and the gauge function of the holonomies see the distance from the flat field**, up to `m²`. -/
theorem coercive2 : ∃ C : ℝ, 0 < C ∧ ∀ (t a l m : ℕ) [NeZero t] [NeZero a] [NeZero l], (∀ μ, side t a l μ ≤ m) → ∀ u : Lk (BX t a l), (∀ x μ, tr x μ → u x μ = 1) →
    dist (Bg.quL u) 1 ^ 2 ≤ C * m ^ 2 * ((bg t a l).act u + G₁ (hub u)) := by
  obtain ⟨c₀, hc₀, h0⟩ := holLow
  refine ⟨3136 + 153664 / c₀, by positivity, fun t a l m _ _ _ hm u hu => ?_⟩
  have hm1 := m_pos hm
  have hS := (bg t a l).act_nonneg u
  have hG := G₁_nonneg (hub u)
  set S := (bg t a l).act u
  set E := S + G₁ (hub u) with hE
  have hE0 : 0 ≤ E := add_nonneg hS hG
  set δ := √(2 * S) with hδ
  have hδ0 : 0 ≤ δ := sqrt_nonneg _
  have hsq : δ ^ 2 = 2 * S := sq_sqrt (by positivity)
  have hm2 : (1 : ℝ) ≤ m ^ 2 := one_le_pow₀ hm1
  set D := dist (Bg.quL (hub u)) 1 with hD
  have hD0 : 0 ≤ D := dist_nonneg
  have h1 : dist (Bg.quL u) 1 ≤ 28 * (m * δ) + D := by
    refine (dist_pi_le_iff (by positivity)).2 fun x => (dist_pi_le_iff (by positivity)).2 fun ν => ?_
    rw [dist_eq_norm]
    show ‖qu (u x ν) - 1‖ ≤ _
    by_cases hw : wall ν x
    · have a1 := hub_near hu hm hw
      have a2 : ‖qu (u (bs ν) ν) - 1‖ ≤ D := by
        have b1 := dist_le_pi_dist (Bg.quL (hub u) (0, 0, 0, 0)) ((1 : QL X₁) (0, 0, 0, 0)) ν
        have b2 := dist_le_pi_dist (Bg.quL (hub u)) (1 : QL X₁) (0, 0, 0, 0)
        rw [dist_eq_norm] at b1
        exact b1.trans b2
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a1 a2)
    · have a1 := (one_sum hu hw).trans (pth_le hm u x ν)
      have a3 : 0 ≤ (m : ℝ) * δ := by positivity
      linarith
  have h2 : D ^ 2 ≤ 76832 * m ^ 2 * E / c₀ := by
    rw [le_div_iff₀ hc₀]
    have a1 := h0 (hub u)
    have a2 := hub_small2 hu hm
    nlinarith [mul_nonneg (sub_nonneg.2 hm2) hG]
  have h3 : (28 * (m * δ)) ^ 2 ≤ 1568 * m ^ 2 * E := by
    have e : (28 * ((m : ℝ) * δ)) ^ 2 = 784 * m ^ 2 * δ ^ 2 := by ring
    rw [e, hsq]
    have : (0 : ℝ) ≤ m ^ 2 := by positivity
    nlinarith [mul_nonneg this hG]
  calc dist (Bg.quL u) 1 ^ 2 ≤ (28 * (m * δ) + D) ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
    _ ≤ 2 * (28 * (m * δ)) ^ 2 + 2 * D ^ 2 := by nlinarith [sq_nonneg (28 * ((m : ℝ) * δ) - D)]
    _ ≤ 2 * (1568 * m ^ 2 * E) + 2 * (76832 * m ^ 2 * E / c₀) := by linarith
    _ = _ := by field_simp; ring

end RH.SwapGrowth

end

#print axioms RH.SwapGrowth.hub_near
#print axioms RH.SwapGrowth.hub_small2
#print axioms RH.SwapGrowth.coercive2
