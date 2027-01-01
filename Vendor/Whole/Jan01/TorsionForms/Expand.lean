import Vendor.Whole.Jan01.TorsionForms.Pairings
import Vendor.Whole.Jan01.FromSymmetry.Groups

/-!
# A pairing, written in the axes

The value of a pair is a skew table (a turning). A reading that is linear in each row, cut by a pairing `π`, is the sum over all ways `s` to put an axis on each direction, of the components (`wt`) times one number (`tens F π s`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.FromSymmetry

variable {m n : ℕ}

/-- The turnings: skew tables. -/
def Sk (n : ℕ) : Submodule ℝ (Mat n) where
  carrier := {w | wᵀ = -w}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb; show (a + b)ᵀ = _; rw [transpose_add, show aᵀ = -a from ha, show bᵀ = -b from hb]; abel
  smul_mem' := by intro t a ha; show (t • a)ᵀ = _; rw [transpose_smul, show aᵀ = -a from ha, smul_neg]

/-- Half the turning from the axis `b` to the axis `c`. -/
def halfTurn (b c : Fin n) : Sk n := ⟨(1 / 2 : ℝ) • Matrix.of fun p q => wd (ax b) (ax c) p q, by
  show _ᵀ = -_; ext p q; simp only [transpose_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.of_apply, smul_eq_mul, wd]; ring⟩

theorem halfTurn_swap (b c : Fin n) : halfTurn c b = -halfTurn b c := by
  refine Subtype.ext ?_; ext p q
  show (1 / 2 : ℝ) * wd (ax c) (ax b) p q = -((1 / 2 : ℝ) * wd (ax b) (ax c) p q)
  simp only [wd]; ring

theorem sk_expand (w : Sk n) : w = ∑ γ : Fin n × Fin n, w.1 γ.1 γ.2 • halfTurn γ.1 γ.2 := by
  refine Subtype.ext ?_; ext p q
  have h : w.1 q p = -w.1 p q := congrFun (congrFun (show w.1ᵀ = -w.1 from w.2) p) q
  rw [Submodule.coe_sum, Matrix.sum_apply, Fintype.sum_prod_type]
  have e : ∀ b c, (w.1 b c • halfTurn b c : Sk n).1 p q = (1 / 2) * (w.1 b c * (ax b p * ax c q)) - (1 / 2) * (w.1 b c * (ax b q * ax c p)) := fun b c => by
    show w.1 b c * ((1 / 2 : ℝ) * wd (ax b) (ax c) p q) = _; simp only [wd]; ring
  simp only [e, sum_sub_distrib, ← mul_sum]
  have pick : ∀ p q, ∑ b, ∑ c, w.1 b c * (ax b p * ax c q) = w.1 p q := fun p q => by simp [ax]
  rw [pick, pick, h]; ring

/-- **One number**: the reading on axes, cut by `π`. -/
def tens (F : Reading m (Fin n → ℝ) (Sk n)) (π : Fin m → Fin m) (s : Fin m → Fin n) : ℝ := F (cutX π fun l => ax (s l)) (cutY π fun l k => halfTurn (s l) (s k))

/-- The components: each direction alone brings one of its vector, each pair one of its turning. -/
def wt (π : Fin m → Fin m) (x : Fin m → Fin n → ℝ) (y : Fin m → Fin m → Mat n) (s : Fin m → Fin n) : ℝ := ∏ l, if π l = l then x l (s l) else if l < π l then y l (π l) (s l) (s (π l)) else 1

section

variable {F : Reading m (Fin n → ℝ) (Sk n)} (hF : RowLin F) {π : Fin m → Fin m} (hπ : ∀ l, π (π l) = l)

/-- The data made of one thing for each direction alone or first in its pair. -/
def mkX (π : Fin m → Fin m) (z : {l // l ≤ π l} → (Fin n → ℝ) × Sk n) (l : Fin m) : Fin n → ℝ := if h : l ≤ π l then (if π l = l then (z ⟨l, h⟩).1 else 0) else 0
def mkY (π : Fin m → Fin m) (z : {l // l ≤ π l} → (Fin n → ℝ) × Sk n) (l k : Fin m) : Sk n :=
  if π l = k ∧ l ≠ k then (if h : l ≤ π l then (z ⟨l, h⟩).2 else if h : k ≤ π k then -(z ⟨k, h⟩).2 else 0) else 0

include hπ

theorem mkY_skew (z : {l // l ≤ π l} → (Fin n → ℝ) × Sk n) : Skew (mkY π z) := fun i j => by
  unfold mkY
  by_cases h1 : π i = j ∧ i ≠ j
  · obtain ⟨rfl, h2⟩ := h1
    rw [if_pos ⟨hπ i, Ne.symm h2⟩, if_pos ⟨rfl, h2⟩]
    by_cases h3 : i ≤ π i
    · have h4 : ¬π i ≤ π (π i) := by rw [hπ]; exact fun h => h2 (le_antisymm h3 h)
      rw [dif_neg h4, dif_pos h3, dif_pos h3]
    · have h4 : π i ≤ π (π i) := by rw [hπ]; exact le_of_not_ge h3
      rw [dif_pos h4, dif_neg h3, dif_pos h4, neg_neg]
  · rw [if_neg h1, if_neg, neg_zero]
    rintro ⟨h2, h3⟩; exact h1 ⟨by rw [← h2, hπ], Ne.symm h3⟩

theorem mk_update (z : {l // l ≤ π l} → (Fin n → ℝ) × Sk n) (i : {l // l ≤ π l}) (p : (Fin n → ℝ) × Sk n) :
    mkX π (Function.update z i p) = Function.update (mkX π z) i.1 (if π i.1 = i.1 then p.1 else 0) ∧ mkY π (Function.update z i p) = setY (mkY π z) i.1 (Pi.single (π i.1) p.2) := by
  obtain ⟨i, hi⟩ := i
  constructor
  · funext l; by_cases h : l = i
    · subst h; simp [mkX, hi]
    · simp only [Function.update_of_ne h, mkX]
      by_cases h2 : l ≤ π l
      · rw [dif_pos h2, dif_pos h2, Function.update_of_ne (fun e => h (congrArg Subtype.val e))]
      · rw [dif_neg h2, dif_neg h2]
  · funext l k
    unfold setY mkY
    by_cases h1 : l = i
    · subst h1; rw [if_pos rfl]
      by_cases h2 : k = l
      · rw [if_pos h2, if_neg fun h => h.2 h2.symm]
      · rw [if_neg h2, Pi.single_apply]
        by_cases h3 : k = π l
        · rw [if_pos ⟨h3.symm, Ne.symm h2⟩, if_pos h3, dif_pos hi, Function.update_self]
        · rw [if_neg fun h => h3 h.1.symm, if_neg h3]
    · rw [if_neg h1]
      by_cases h2 : k = i
      · subst h2; rw [if_pos rfl, Pi.single_apply]
        by_cases h3 : l = π k
        · have h4 : ¬l ≤ π l := by rw [h3, hπ]; exact fun h => h1 (h3.trans (le_antisymm h hi))
          rw [if_pos ⟨by rw [h3, hπ], h1⟩, if_pos h3, dif_neg h4, dif_pos hi, Function.update_self]
        · rw [if_neg fun h => h3 (by rw [← h.1, hπ]), if_neg h3, neg_zero]
      · rw [if_neg h2]
        have e1 : ∀ h, Function.update z ⟨i, hi⟩ p ⟨l, h⟩ = z ⟨l, h⟩ := fun h => Function.update_of_ne (fun e => h1 (congrArg Subtype.val e)) _ _
        have e2 : ∀ h, Function.update z ⟨i, hi⟩ p ⟨k, h⟩ = z ⟨k, h⟩ := fun h => Function.update_of_ne (fun e => h2 (congrArg Subtype.val e)) _ _
        simp only [e1, e2]

include hF

/-- The reading as a multilinear map of these. -/
def multi : MultilinearMap ℝ (fun _ : {l // l ≤ π l} => (Fin n → ℝ) × Sk n) ℝ :=
  MultilinearMap.mk' (fun z => F (mkX π z) (mkY π z))
    (fun z i p q => by
      have := hF (mkX π z) (mkY π z) (mkY_skew hπ z) i.1 (if π i.1 = i.1 then p.1 else 0) (if π i.1 = i.1 then q.1 else 0) (Pi.single (π i.1) p.2) (Pi.single (π i.1) q.2) 1 1
      simp only [(mk_update hπ z i _).1, (mk_update hπ z i _).2]
      rw [one_mul, one_mul] at this; rw [← this]; congr 2
      · split_ifs <;> simp
      · simp [Pi.single_add])
    fun z i t p => by
      have := hF (mkX π z) (mkY π z) (mkY_skew hπ z) i.1 (if π i.1 = i.1 then p.1 else 0) 0 (Pi.single (π i.1) p.2) 0 t 0
      simp only [(mk_update hπ z i _).1, (mk_update hπ z i _).2]
      rw [zero_mul, add_zero] at this; rw [smul_eq_mul, ← this]; congr 2
      · split_ifs <;> simp
      · simp [Pi.single_smul]

/-- **The cut reading, in the axes.** -/
theorem cut_expand (x : Fin m → Fin n → ℝ) {y : Fin m → Fin m → Sk n} (hy : Skew y) : F (cutX π x) (cutY π y) = ∑ s : Fin m → Fin n, wt π x (fun l k => (y l k).1) s * tens F π s := by
  let z : {l // l ≤ π l} → (Fin n → ℝ) × Sk n := fun l => if π l.1 = l.1 then (x l.1, 0) else (0, y l.1 (π l.1))
  let cf : {l // l ≤ π l} → Fin n × Fin n → ℝ := fun l γ => if π l.1 = l.1 then (if γ.1 = γ.2 then x l.1 γ.1 else 0) else (y l.1 (π l.1)).1 γ.1 γ.2
  let bs : {l // l ≤ π l} → Fin n × Fin n → (Fin n → ℝ) × Sk n := fun l γ => if π l.1 = l.1 then (ax γ.1, 0) else (0, halfTurn γ.1 γ.2)
  have hz : z = fun l => ∑ γ, cf l γ • bs l γ := by
    funext l; simp only [z, cf, bs]
    by_cases h : π l.1 = l.1
    · simp only [if_pos h]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum, Fintype.sum_prod_type]
        funext a
        have e : ∀ b c : Fin n, ((if b = c then x l.1 b else 0) • ((ax b, 0) : (Fin n → ℝ) × Sk n)).1 a = if b = c then x l.1 b * ax b a else 0 := fun b c => by
          show (if b = c then x l.1 b else 0) * ax b a = _; split_ifs <;> simp
        simp only [Finset.sum_apply, e]
        simp [ax]
      · rw [Prod.snd_sum]; exact (sum_eq_zero fun γ _ => smul_zero _).symm
    · simp only [if_neg h]
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_sum]; simp
      · rw [Prod.snd_sum]; exact sk_expand _
  have e0 : F (cutX π x) (cutY π y) = multi hF hπ z := by
    show _ = F _ _
    congr 1
    · funext l; unfold cutX mkX
      by_cases h : π l = l
      · rw [if_pos h, dif_pos h.symm.le, if_pos h]; simp [z, h]
      · rw [if_neg h]; split_ifs <;> rfl
    · funext l k; unfold cutY mkY
      by_cases h : π l = k ∧ l ≠ k
      · obtain ⟨rfl, h2⟩ := h
        rw [if_pos ⟨rfl, h2⟩, if_pos ⟨rfl, h2⟩]
        by_cases h3 : l ≤ π l
        · rw [dif_pos h3]; simp [z, Ne.symm h2]
        · have h4 : π l ≤ π (π l) := by rw [hπ]; exact le_of_not_ge h3
          rw [dif_neg h3, dif_pos h4]; simp only [z, hπ, if_neg h2]; exact hy (π l) l
      · rw [if_neg h, if_neg h]
  rw [e0, hz, MultilinearMap.map_sum]
  simp only [MultilinearMap.map_smul_univ, smul_eq_mul]
  symm
  refine Finset.sum_of_injOn (fun s l => (s l.1, s (π l.1))) (fun s _ s' _ h => ?_) (fun _ _ => mem_coe.2 (mem_univ _)) (fun γ _ hγ => ?_) fun s _ => ?_
  · funext l
    by_cases h1 : l ≤ π l
    · exact congrArg Prod.fst (congrFun h ⟨l, h1⟩)
    · have h4 : π l ≤ π (π l) := by rw [hπ]; exact le_of_not_ge h1
      have := congrArg Prod.snd (congrFun h ⟨π l, h4⟩)
      simpa only [hπ] using this
  · by_cases h : ∃ l : {l // l ≤ π l}, π l.1 = l.1 ∧ (γ l).1 ≠ (γ l).2
    · obtain ⟨l, h1, h2⟩ := h
      rw [prod_eq_zero (mem_univ l) (by simp only [cf, if_pos h1, if_neg h2]), zero_mul]
    · push Not at h
      refine absurd ⟨fun l => if h1 : l ≤ π l then (γ ⟨l, h1⟩).1 else (γ ⟨π l, by rw [hπ]; exact le_of_not_ge h1⟩).2, mem_coe.2 (mem_univ _), ?_⟩ hγ
      funext ⟨l, hl⟩
      refine Prod.ext ?_ ?_
      · show dite _ _ _ = _; rw [dif_pos hl]
      · show dite _ _ _ = _
        by_cases h1 : π l = l
        · rw [dif_pos (by rw [hπ]; exact h1.le)]
          have e : (⟨π l, by rw [hπ]; exact h1.le⟩ : {l // l ≤ π l}) = ⟨l, hl⟩ := Subtype.ext h1
          rw [e]; exact h _ h1
        · have h2 : ¬π l ≤ π (π l) := by rw [hπ]; exact fun h => h1 (le_antisymm h hl)
          rw [dif_neg h2]
          have e : (⟨π (π l), by rw [hπ]; exact hl⟩ : {l // l ≤ π l}) = ⟨l, hl⟩ := Subtype.ext (hπ l)
          exact congrArg (fun q => (γ q).2) e
  · congr 1
    · have : wt π x (fun l k => (y l k).1) s = ∏ l ∈ univ.filter fun l => l ≤ π l, if π l = l then x l (s l) else (y l (π l)).1 (s l) (s (π l)) := by
        rw [prod_filter]; refine prod_congr rfl fun l _ => ?_
        by_cases h1 : π l = l
        · rw [if_pos h1, if_pos h1.symm.le, if_pos h1]
        · rw [if_neg h1, if_neg h1]
          by_cases h2 : l ≤ π l
          · rw [if_pos (lt_of_le_of_ne h2 (Ne.symm h1)), if_pos h2]
          · rw [if_neg (fun h => h2 h.le), if_neg h2]
      rw [this, Finset.prod_subtype (univ.filter fun l => l ≤ π l) (p := fun l => l ≤ π l) (fun l => by simp)]
      refine prod_congr rfl fun l _ => ?_
      simp only [cf]
      by_cases h1 : π l.1 = l.1
      · rw [if_pos h1, if_pos h1, if_pos (by rw [h1])]
      · rw [if_neg h1, if_neg h1]
    · show F _ _ = F _ _
      congr 1
      · funext l; unfold cutX mkX
        by_cases h : π l = l
        · rw [if_pos h, dif_pos h.symm.le, if_pos h]; simp [bs, h]
        · rw [if_neg h]; split_ifs <;> rfl
      · funext l k; unfold cutY mkY
        by_cases h : π l = k ∧ l ≠ k
        · obtain ⟨rfl, h2⟩ := h
          rw [if_pos ⟨rfl, h2⟩, if_pos ⟨rfl, h2⟩]
          by_cases h3 : l ≤ π l
          · rw [dif_pos h3]; simp [bs, Ne.symm h2]
          · have h4 : π l ≤ π (π l) := by rw [hπ]; exact le_of_not_ge h3
            rw [dif_neg h3, dif_pos h4]; simp only [bs, hπ, if_neg h2]; exact halfTurn_swap _ _
        · rw [if_neg h, if_neg h]

end

end RH.TorsionForms
