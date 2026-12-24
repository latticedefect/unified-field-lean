import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossProfile

set_option autoImplicit false

namespace R35.Cross

private theorem rank_lt (r s : Fin 4) (hr : r = 3) (hs : s ≠ r) : s.val < 3 := by
  omega

namespace Pattern

variable (P : Pattern)

/-- The axis of weight 8 controls the displacement even for shifted times. -/
theorem heavy_axis (a : Axis) (ha : P.perm a.castSucc = 3) :
    P.incoming a = P.neg a.castSucc := by
  have hb : (P.perm 3).val < 3 := rank_lt _ _ ha (P.perm.injective.ne (by
    fin_cases a <;> decide))
  have hw : -4 ≤ P.wt 3 ∧ P.wt 3 ≤ 4 := by
    have hx : ∀ (s : Fin 4) (b : Bool), s.val < 3 →
        -4 ≤ (if b then (-1 : ℤ) else 1) * 2 ^ s.val ∧
        (if b then (-1 : ℤ) else 1) * 2 ^ s.val ≤ 4 := by decide
    exact hx _ _ hb
  have he : P.wt a.castSucc = if P.neg a.castSucc then -8 else 8 := by
    rw [wt, ha]
    cases P.neg a.castSucc <;> decide
  unfold incoming dt
  rw [he]
  cases P.neg a.castSucc <;> simp only [Bool.false_eq_true, if_false, if_true]
  · apply decide_eq_false
    split_ifs <;> omega
  · apply decide_eq_true
    split_ifs <;> omega

theorem triangle_label (a b : Axis) : P.labels (tri P.m a,tri P.m b) = 0 := by
  have h : ∀ (m : Fin 4) (i : Axis), side m (tri m i) = false := by decide
  simp [labels, tilted, right, left, h]

theorem neutral (hp : P.perm 3 = 3) (e : E) : P.labels e = 0 := by
  have h (a : Axis) : P.perm a.castSucc ≠ 3 :=
    fun he => (show a.castSucc ≠ (3 : Fin 4) by fin_cases a <;> decide) (P.perm.injective (he.trans hp.symm))
  simp [labels, tilted, h]

theorem split_five (hm : P.m = 2) (hs : P.splitSides) :
    P.incoming 0 ≠ P.incoming 1 ∧ P.io = {(v0,v2)} := by
  have h : ∀ (a b c : Bool), (crossing 2 ![a,b,c]).card = 1 →
      a ≠ b ∧ crossing 2 ![a,b,c] = {(v0,v2)} := by decide
  have he : P.incoming = ![P.incoming 0,P.incoming 1,P.incoming 2] := by
    funext a
    fin_cases a <;> rfl
  have hi : P.io = crossing 2 ![P.incoming 0,P.incoming 1,P.incoming 2] :=
    congrArg₂ crossing hm he
  rw [hi]
  apply h
  rw [← hi, io_size, if_pos hs, hm]
  rfl

/-- Exact label tuple in fixed edge order 04,03,24,12,02. -/
def fiveLabels : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (P.labels (v0,v4), P.labels (v0,v3), P.labels (v2,v4), P.labels (v1,v2), P.labels (v0,v2))

theorem split_five_labels (hm : P.m = 2) (hs : P.splitSides) :
    (P.perm 0 = 3 → P.fiveLabels = (0,0,0,1,-1)) ∧
    (P.perm 1 = 3 → P.fiveLabels = (0,1,0,0,-1)) ∧
    (P.perm 2 = 3 → P.fiveLabels = (1,0,-1,0,0) ∨ P.fiveLabels = (-1,0,1,0,0)) ∧
    (P.perm 3 = 3 → P.fiveLabels = (0,0,0,0,0)) := by
  have hn := (P.split_five hm hs).1
  have h (a b : Fin 4) (ha : P.perm a = 3) (hab : b ≠ a) : P.perm b ≠ 3 :=
    fun he => hab (P.perm.injective (he.trans ha.symm))
  have hc0 : (0 : Axis).castSucc = 0 := rfl
  have hc1 : (1 : Axis).castSucc = 1 := rfl
  have hc2 : (2 : Axis).castSucc = 2 := rfl
  refine ⟨fun ha => ?_,fun ha => ?_,fun ha => ?_,fun ha => ?_⟩
  · have hb := h 0 1 ha (by decide)
    have hc := h 0 2 ha (by decide)
    have hd := P.heavy_axis 0 ha
    rw [hc0] at hd
    simp [fiveLabels,labels,tilted,tiltSign,v0,v1,v2,v3,v4,left,right,hm,side,
      hc0,hc1,hc2,ha,hb,hc,← hd]
    cases h0 : P.incoming 0 <;> cases h1 : P.incoming 1 <;> simp_all
  · have hb := h 1 0 ha (by decide)
    have hc := h 1 2 ha (by decide)
    have hd := P.heavy_axis 1 ha
    rw [hc1] at hd
    simp [fiveLabels,labels,tilted,tiltSign,v0,v1,v2,v3,v4,left,right,hm,side,
      hc0,hc1,hc2,ha,hb,hc,← hd]
    cases h0 : P.incoming 0 <;> cases h1 : P.incoming 1 <;> simp_all
  · have hb := h 2 0 ha (by decide)
    have hc := h 2 1 ha (by decide)
    simp [fiveLabels,labels,tilted,tiltSign,v0,v1,v2,v3,v4,left,right,hm,side,
      hc0,hc1,hc2,ha,hb,hc]
    cases h0 : P.incoming 0 <;> cases h1 : P.incoming 1 <;> cases P.neg 2 <;> simp_all
  · simp only [fiveLabels, P.neutral ha]

end Pattern

end R35.Cross
