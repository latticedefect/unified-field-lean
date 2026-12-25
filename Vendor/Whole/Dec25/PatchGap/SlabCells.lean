import Vendor.Whole.Dec25.SpectralWeight.SlabRatio
import Vendor.Whole.Dec25.PatchGap.PatchDecay

/-!
# The cells of the 4D slab as patches

The slab of `SlabFlip.lean`: links `Lk n L`, cells `Cl n L` (time plaquettes with two links, spatial plaquettes with four), the slice `0`
held at `y`.

* `slabW ω y`: the weight of the slab with the slice `0` held; `cellS p`: the links of the cell `p` after the slice `0`.
* **`cell_unique`**: for `L ≥ 3` two different links lie in at most one common cell.
* **`slab_splits`**: the weight factorises between two links that share no cell.
* `card_near`: at most `24` links share a cell with a given one. `cell_sum`: the losses through a link add up to at most
  `2 δt + 4 δs`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchGap

open MeasureTheory StatementsV3 Function Finset RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge

variable {N n L : ℕ} [NeZero L] (ω : PlaqWeight N)

/-- The weight of the slab with the slice `0` held at `y`. -/
def slabW (y : Lk n L → SUN N) : Wt (SUN N) (Lk n L) where
  w := ⟨fun z => rho ω (ov (later n L) y z), (continuous_rho ω).comp (continuous_ov _ _)⟩
  pos _ := rho_pos ω _

theorem slabW_apply (y z : Lk n L → SUN N) : (slabW ω y).w z = ∏ p : Cl n L, ω.w (hl p (ov (later n L) y z)) := rfl

/-- The free links of a cell. -/
def cellS (p : Cl n L) : Finset (Lk n L) := (lks p).filter fun i => i.1 ≠ 0

theorem mem_cellS {p : Cl n L} {i : Lk n L} : i ∈ cellS p ↔ i ∈ lks p ∧ i.1 ≠ 0 := mem_filter

theorem mem_later {i : Lk n L} : i ∈ later n L ↔ i.1 ≠ 0 := by simp [later]

/-- A cell does not read the links outside it, nor the slice `0`. -/
theorem cell_free (y : Lk n L → SUN N) {p : Cl n L} {i : Lk n L} (hi : i ∉ cellS p) :
    Free i fun z : Lk n L → SUN N => ω.w (hl p (ov (later n L) y z)) := fun z g => by
  show ω.w (hl p (ov (later n L) y (update z i g))) = ω.w (hl p (ov (later n L) y z))
  congr 1
  refine hl_congr p fun k hk => ?_
  unfold ov
  split_ifs with h
  · exact update_of_ne (fun h' : k = i => hi (h' ▸ mem_cellS.2 ⟨hk, mem_later.1 h⟩)) _ _
  · rfl

/-- **The weight factorises between links that share no cell.** -/
theorem slab_splits (y : Lk n L → SUN N) {i j : Lk n L} (hij : i ≠ j) (h : ∀ p : Cl n L, ¬(i ∈ cellS p ∧ j ∈ cellS p)) :
    Splits (slabW ω y) i j := fun z g k => by
  simp only [slabW_apply]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun p _ => ?_
  have hF : ∀ {l : Lk n L}, l ∉ cellS p → ∀ (z : Lk n L → SUN N) (g : SUN N),
      ω.w (hl p (ov (later n L) y (update z l g))) = ω.w (hl p (ov (later n L) y z)) := fun hl z g => cell_free ω y hl z g
  by_cases hi : i ∈ cellS p
  · have hj : j ∉ cellS p := fun hj => h p ⟨hi, hj⟩
    rw [hF hj, hF hj]
  · rw [update_comm hij, hF hi, hF hi, mul_comm]

/-! ## Two links lie in at most one cell -/

/-- The offset of the `k`-th link of a spatial cell of the plane `a`. -/
def offZ (a : Fin 3) (k : Fin 4) : Fin 3 → ℤ :=
  (![0, Pi.single (pl1 a) 1, Pi.single (pl2 a) 1, 0] : Fin 4 → Fin 3 → ℤ) k

/-- The direction of the `k`-th link. -/
def dirK (a : Fin 3) (k : Fin 4) : Fin 3 := (![pl1 a, pl2 a, pl1 a, pl2 a] : Fin 4 → Fin 3) k

theorem off_bound : ∀ (a : Fin 3) (k : Fin 4) (m : Fin 3), 0 ≤ offZ a k m ∧ offZ a k m ≤ 1 := by decide +kernel

theorem off_unique : ∀ (a a' : Fin 3) (k m k' m' : Fin 4), k ≠ m → dirK a k = dirK a' k' → dirK a m = dirK a' m' →
    (∀ r, offZ a m r - offZ a k r = offZ a' m' r - offZ a' k' r) → a = a' ∧ k = k' := by decide +kernel

theorem sEdge_eq (c : Fin n × SliceSite L × Fin 3) (k : Fin 4) :
    sEdge c k = (c.1.succ, c.2.1 + (fun r => ((offZ c.2.2 k r : ℤ) : ZMod L)), dirK c.2.2 k) := by
  have h : ∀ d : Fin 3, (fun r => (((Pi.single d 1 : Fin 3 → ℤ) r : ℤ) : ZMod L)) = (Pi.single d 1 : SliceSite L) := fun d => by
    funext r
    by_cases hr : r = d
    · subst hr; simp
    · simp [hr]
  fin_cases k
  · show (_, _, _) = (_, c.2.1 + (fun r => (((0 : Fin 3 → ℤ) r : ℤ) : ZMod L)), _)
    simp only [Pi.zero_apply, Int.cast_zero]
    congr 2
    exact (add_zero _).symm
  · show (_, sliceShift _ _, _) = (_, c.2.1 + (fun r => (((Pi.single (pl1 c.2.2) 1 : Fin 3 → ℤ) r : ℤ) : ZMod L)), _)
    rw [h]; rfl
  · show (_, sliceShift _ _, _) = (_, c.2.1 + (fun r => (((Pi.single (pl2 c.2.2) 1 : Fin 3 → ℤ) r : ℤ) : ZMod L)), _)
    rw [h]; rfl
  · show (_, _, _) = (_, c.2.1 + (fun r => (((0 : Fin 3 → ℤ) r : ℤ) : ZMod L)), _)
    simp only [Pi.zero_apply, Int.cast_zero]
    congr 2
    exact (add_zero _).symm

theorem spatial_unique (hL : 3 ≤ L) {c c' : Fin n × SliceSite L × Fin 3} {k m k' m' : Fin 4} (hkm : k ≠ m)
    (h1 : sEdge c k = sEdge c' k') (h2 : sEdge c m = sEdge c' m') : c = c' := by
  have h1' := h1
  rw [sEdge_eq, sEdge_eq] at h1 h2
  simp only [Prod.mk.injEq] at h1 h2
  obtain ⟨-, hx1, hd1⟩ := h1
  obtain ⟨-, hx2, hd2⟩ := h2
  have hoff : ∀ r, offZ c.2.2 m r - offZ c.2.2 k r = offZ c'.2.2 m' r - offZ c'.2.2 k' r := fun r => by
    have e1 := congrFun hx1 r
    have e2 := congrFun hx2 r
    simp only [Pi.add_apply] at e1 e2
    have e3 : (((offZ c.2.2 m r - offZ c.2.2 k r - (offZ c'.2.2 m' r - offZ c'.2.2 k' r)) : ℤ) : ZMod L) = 0 := by
      push_cast
      linear_combination e2 - e1
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e3
    have b1 := off_bound c.2.2 m r
    have b2 := off_bound c.2.2 k r
    have b3 := off_bound c'.2.2 m' r
    have b4 := off_bound c'.2.2 k' r
    obtain ⟨q, hq⟩ := e3
    have hL' : (3 : ℤ) ≤ L := by exact_mod_cast hL
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hq1 | hq1
      · nlinarith
      · nlinarith
    rw [hq0, mul_zero] at hq
    linarith
  obtain ⟨ha, hk⟩ := off_unique _ _ _ _ _ _ hkm hd1 hd2 hoff
  subst hk
  exact sEdge_base ha h1'

/-- **Two different links lie in at most one common cell**, for `L ≥ 3`. -/
theorem cell_unique (hL : 3 ≤ L) {i j : Lk n L} (hij : i ≠ j) {p q : Cl n L} (hp : i ∈ lks p ∧ j ∈ lks p) (hq : i ∈ lks q ∧ j ∈ lks q) :
    p = q := by
  have hv : ∀ c : Fin n × SliceSite L × Fin 3, (upL c).1.val = c.1.val + 1 ∧ (loL c).1.val = c.1.val := fun c => by simp [upL, loL]
  have ht : ∀ (c : Fin n × SliceSite L × Fin 3), i ∈ lks (Sum.inl c) → j ∈ lks (Sum.inl c) →
      (i = upL c ∧ j = loL c) ∨ (i = loL c ∧ j = upL c) := fun c h1 h2 => by
    simp only [lks, mem_insert, mem_singleton] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hij
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hij
  have hs : ∀ (c : Fin n × SliceSite L × Fin 3), i ∈ lks (Sum.inr c) → j ∈ lks (Sum.inr c) → i.1 = j.1 := fun c h1 h2 => by
    obtain ⟨k, -, rfl⟩ := mem_image.1 h1
    obtain ⟨m, -, rfl⟩ := mem_image.1 h2
    rw [sEdge_time, sEdge_time]
  have hne : ∀ c : Fin n × SliceSite L × Fin 3, i ∈ lks (Sum.inl c) → j ∈ lks (Sum.inl c) → i.1 ≠ j.1 := fun c h1 h2 h => by
    have h3 := congrArg Fin.val h
    rcases ht c h1 h2 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4, h5, (hv c).1, (hv c).2] at h3 <;> omega
  have hc : ∀ c c' : Fin n × SliceSite L × Fin 3, c.1.val = c'.1.val → c.2 = c'.2 → c = c' := fun c c' h1 h2 =>
    Prod.ext (Fin.ext h1) h2
  rcases p with c | c <;> rcases q with c' | c'
  · have h1 := ht c hp.1 hp.2
    have h2 := ht c' hq.1 hq.2
    have a := hv c
    have b := hv c'
    rcases h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
    · have e := h4.symm.trans h6
      have e1 := congrArg (fun l : Lk n L => l.1.val) e
      simp only [a.2, b.2] at e1
      exact congrArg Sum.inl (hc _ _ e1 (congrArg (fun l : Lk n L => l.2) e))
    · have e1 := congrArg (fun l : Lk n L => l.1.val) (h3.symm.trans h5)
      have e2 := congrArg (fun l : Lk n L => l.1.val) (h4.symm.trans h6)
      simp only [a.1, a.2, b.1, b.2] at e1 e2
      omega
    · have e1 := congrArg (fun l : Lk n L => l.1.val) (h3.symm.trans h5)
      have e2 := congrArg (fun l : Lk n L => l.1.val) (h4.symm.trans h6)
      simp only [a.1, a.2, b.1, b.2] at e1 e2
      omega
    · have e := h3.symm.trans h5
      have e1 := congrArg (fun l : Lk n L => l.1.val) e
      simp only [a.2, b.2] at e1
      exact congrArg Sum.inl (hc _ _ e1 (congrArg (fun l : Lk n L => l.2) e))
  · exact absurd (hs c' hq.1 hq.2) (hne c hp.1 hp.2)
  · exact absurd (hs c hp.1 hp.2) (hne c' hq.1 hq.2)
  · obtain ⟨k, -, hk⟩ := mem_image.1 hp.1
    obtain ⟨m, -, hm⟩ := mem_image.1 hp.2
    obtain ⟨k', -, hk'⟩ := mem_image.1 hq.1
    obtain ⟨m', -, hm'⟩ := mem_image.1 hq.2
    refine congrArg Sum.inr (spatial_unique hL (fun h : k = m => hij ?_) (hk.trans hk'.symm) (hm.trans hm'.symm))
    rw [← hk, ← hm, h]

/-- The depths of the links of a cell differ by at most one. -/
theorem cell_depth (p : Cl n L) {i j : Lk n L} (hi : i ∈ cellS p) (hj : j ∈ cellS p) : i.1.val ≤ j.1.val + 1 := by
  have hi := (mem_cellS.1 hi).1
  have hj := (mem_cellS.1 hj).1
  rcases p with c | c
  · simp only [lks, mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp only [upL, loL, Fin.val_succ, Fin.val_castSucc] <;> omega
  · obtain ⟨k, -, rfl⟩ := mem_image.1 hi
    obtain ⟨m, -, rfl⟩ := mem_image.1 hj
    rw [sEdge_time, sEdge_time]; omega

theorem card_lks (p : Cl n L) : (lks p).card ≤ 4 := by
  rcases p with c | c
  · exact (card_insert_le _ _).trans (by simp)
  · exact card_image_le.trans (by simp)

/-- **At most `24` links share a cell with a given one.** -/
theorem card_near (j : Lk n L) : (univ.filter fun i => ∃ p ∈ (univ : Finset (Cl n L)), i ∈ cellS p ∧ j ∈ cellS p).card ≤ 24 := by
  classical
  have h : (univ.filter fun i => ∃ p ∈ (univ : Finset (Cl n L)), i ∈ cellS p ∧ j ∈ cellS p) ⊆ (star j).biUnion lks := fun i hi => by
    obtain ⟨p, -, h1, h2⟩ := (mem_filter.1 hi).2
    exact mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_univ _, (mem_cellS.1 h2).1⟩, (mem_cellS.1 h1).1⟩
  refine (card_le_card h).trans ((card_biUnion_le_card_mul _ _ 4 fun p _ => card_lks p).trans ?_)
  have := card_star_le j
  omega

/-- The losses of the cells: `δt` for a time cell, `δs` for a spatial one. -/
def cellD (δt δs : ℝ) : Cl n L → ℝ
  | Sum.inl _ => δt
  | Sum.inr _ => δs

/-- **The losses through a link** add up to at most `2 δt + 4 δs`. -/
theorem cell_sum {δt δs : ℝ} (ht : 0 ≤ δt) (hs : 0 ≤ δs) (i : Lk n L) :
    ∑ p ∈ (univ : Finset (Cl n L)).filter (fun p => i ∈ cellS p), cellD δt δs p ≤ 2 * δt + 4 * δs := by
  have h := star_sum_le i (cellD δt δs) ht ht hs (fun _ _ => le_rfl) (fun _ _ => le_rfl) fun _ _ => le_rfl
  refine (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ?_).trans (h.trans (le_of_eq (by ring)))
  · exact mem_filter.2 ⟨mem_univ _, (mem_cellS.1 (mem_filter.1 hp).2).1⟩
  · rcases p with c | c
    · exact ht
    · exact hs

end RH.PatchGap

#print axioms RH.PatchGap.slab_splits
#print axioms RH.PatchGap.cell_unique
#print axioms RH.PatchGap.card_near
#print axioms RH.PatchGap.cell_sum
