import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RSWind
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RSIntegral

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Compactified (halfReTr)
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L

def strand (z : LatticeSite L) (t : ℕ) : Finset (Link L) :=
  (Finset.range L).image (fun i => (pt z t i, 1))

omit [NeZero L] in
private theorem strand_index (z : LatticeSite L) (t : ℕ) {i j : ℕ} (hi : i < L) (hj : j < L)
    (he : pt z t i 1 = pt z t j 1) : i = j := by
  simp only [pt, Pi.add_apply, Pi.single_eq_same] at he
  have h := congrArg ZMod.val (add_left_cancel he)
  rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at h

omit [NeZero L] in
theorem strand_card (z : LatticeSite L) (t : ℕ) : (strand z t).card = L := by
  rw [strand, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj he
  exact strand_index z t (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    (congrArg (fun k : Link L => k.1 1) he)

omit [NeZero L] in
theorem strand_in (z : LatticeSite L) (t : ℕ) (S : Finset (Link L))
    (hs : ∀ v : LatticeSite L, v 0 = z 0 + (t : ZMod L) → (v, (1 : Fin 4)) ∈ S) :
    strand z t ⊆ S := by
  intro e he
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  exact hs _ (by simp only [pt, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0:Fin 4) ≠ 1), add_zero])

theorem strand_separated (z : LatticeSite L) (t : ℕ) :
    ∀ e ∈ strand z t, ∀ f ∈ strand z t, e ≠ f → ¬ coface e f := by
  intro e he f hf hne
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf
  rintro ⟨⟨y,a,b⟩, hq, hei, hfj⟩
  unfold faces at hq
  have hab : a < b := (Finset.mem_filter.mp hq).2
  have hpos (x : LatticeSite L) (d : Fin 4) (hk : (x,d) ∈ plaqLinks y a b) :
      x d = y d := by
    simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk
    rcases hk with ⟨h,_⟩ | ⟨h,hd⟩ | ⟨h,hd⟩ | ⟨h,_⟩
    · exact congrFun h d
    · rw [h,hd]
      simp only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne hab.ne', add_zero]
    · rw [h,hd]
      simp only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne hab.ne, add_zero]
    · exact congrFun h d
  have hij := strand_index z t (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
    ((hpos _ 1 hei).trans (hpos _ 1 hfj).symm)
  exact hne (by rw [hij])

private theorem strand_mixed (x y : SUN 2) : mixed (negI * x) y = -mixed x y := by
  have h (g : SUN 2) : halfReTr (negI * g) = -halfReTr g := by
    unfold halfReTr
    rw [coe_mul_SUN]
    change (Matrix.trace ((-1 : Matrix (Fin 2) (Fin 2) ℂ) * g.val)).re / 2 = _
    rw [neg_one_mul, Matrix.trace_neg, Complex.neg_re, neg_div]
  unfold mixed
  rw [mul_assoc, h, h]
  ring

theorem reading_odd (z : LatticeSite L) (t : ℕ) (e : Link L) (he : e ∈ strand z t) (u : Ω) :
    reading z t (toggle e u) = -reading z t u := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
  have hil := Finset.mem_range.mp hi
  let v := toggle (pt z t i, 1) u
  have hx (s : ℕ) (hs : s ≤ L) : horizontal v z t s =
      if i < s then negI * horizontal u z t s else horizontal u z t s := by
    induction s with
    | zero => simp [horizontal]
    | succ s ih =>
      rw [horizontal, horizontal, ih (by omega)]
      by_cases heq : s = i
      · subst s
        rw [if_neg (lt_irrefl i), if_pos (Nat.lt_succ_self i)]
        change horizontal u z t i * toggle (pt z t i, 1) u (pt z t i) 1 = _
        rw [toggle, if_pos rfl, ← mul_assoc, ← negI_comm, mul_assoc]
      have hn : (pt z t s, (1 : Fin 4)) ≠ (pt z t i, 1) := by
        intro h
        exact heq (strand_index z t (by omega) hil (congrArg (fun k : Link L => k.1 1) h))
      have hv : v (pt z t s) 1 = u (pt z t s) 1 := if_neg hn
      rw [hv]
      by_cases h : i < s
      · rw [if_pos h, if_pos (show i < s+1 by omega), mul_assoc]
      · rw [if_neg h, if_neg (show ¬i < s+1 by omega)]
  have hy (s : ℕ) : tran v (pt z t 0) s = tran u (pt z t 0) s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [tran, tran, ih]
      simp [v, toggle]
  change mixed (horizontal v z t L) (tran v (pt z t 0) L) = -mixed (horizontal u z t L)
    (tran u (pt z t 0) L)
  rw [hx L le_rfl, if_pos hil, hy, strand_mixed]

theorem reading_fixed (z : LatticeSite L) (t t' : ℕ)
    (hne : (t : ZMod L) ≠ (t' : ZMod L)) (e : Link L) (he : e ∈ strand z t) (u : Ω) :
    reading z t' (toggle e u) = reading z t' u := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
  let S := Finset.univ.filter (fun k : Link L => k.1 0 = z 0 + (t' : ZMod L))
  apply reading_support S z t' (fun _ hv _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩)
  rintro ⟨v,d⟩ hk
  have hn : (v,d) ≠ (pt z t i, (1 : Fin 4)) := by
    intro h
    have hx := (Finset.mem_filter.mp hk).2
    rw [h] at hx
    change pt z t i 0 = z 0 + (t' : ZMod L) at hx
    have ht : pt z t i 0 = z 0 + (t : ZMod L) := by
      simp only [pt, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0:Fin 4) ≠ 1), add_zero]
    exact hne (add_left_cancel (ht.symm.trans hx))
  exact if_neg hn

end R35.Twist
