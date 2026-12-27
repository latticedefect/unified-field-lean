import Vendor.Whole.Dec27.PrimeOrbits.LinkCount
import Vendor.Whole.Dec23.TransferOperator.SliceKernel

/-!
# On a slice the spin lines close: the lightest orbit has four links, and a twist has one in every layer

The links of the slice `(ℤ/L)³` are `Lk L = SliceSite L × Fin 3`, `G` any compact group.

* `rot`: a gauge turn, `z(x, i) ↦ g(x) z(x, i) g(x + eᵢ)⁻¹`; `GaugeInv f`: `f` does not see it. That is Gauss's law.
* `leaf_zero`: a gauge invariant function cannot carry spin on a link that ends alone at a vertex: a turn at that vertex would move the link and nothing else.
* `exists_leaf`: for `L ≥ 4`, one, two or three links always leave such a vertex. The proof is a height: one step changes `x₀ + x₁ + x₂` by `±1`, and three signs add up to `±1` or `±3`.
* **`orbit_floor`**: so a gauge invariant function of mean zero pays at least four factors, `u⁴`, in every volume.
* `flip ζ`: the centre element `ζ` on the links that cross the plane `x₀ = 0`.
* **`twist_floor`**: a gauge invariant function that the flip multiplies by `s ≠ 1` carries spin on a crossing link in every one of the `L` layers, so it pays `u^L`. If one layer has none, a turn by `ζ⁻¹` on the layers in between moves the flip onto that layer, where the function does not look.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PrimeOrbits

open MeasureTheory Function RH.PatchGap RH.TransferOperator

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]

/-! ### Turning every link on both sides -/

section turn

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- `z l ↦ a l · z l · b l`. -/
def two (a b : I → G) (z : I → G) : I → G := fun l => a l * z l * b l

theorem two_update (a b z : I → G) (i : I) (g : G) : two a b (update z i g) = update (two a b z) i (a i * g * b i) := by
  funext l
  by_cases h : l = i
  · subst h; simp [two]
  · simp [two, h]

/-- An average keeps the way a function answers to a turn. -/
theorem av_two {a b : I → G} {s : ℝ} {f : C(I → G, ℝ)} (h : ∀ z, f (two a b z) = s * f z) (i : I) (z : I → G) : av ν i f (two a b z) = s * av ν i f z := by
  rw [av_apply, av_apply, ← integral_const_mul]
  have e : ∀ g, s * f (update z i g) = f (update (two a b z) i (a i * g * b i)) := fun g => by rw [← two_update, h]
  simp only [e]
  exact ((integral_mul_left_eq_self (μ := ν) (fun v => f (update (two a b z) i (v * b i))) (a i)).trans (integral_mul_right_eq_self (μ := ν) (fun v => f (update (two a b z) i v)) (b i))).symm

theorem free_of_av {i : I} {f : C(I → G, ℝ)} (h : av ν i f = f) : Free i f := by
  have := av_free ν i f
  rwa [h] at this

/-- A function with no spin off `T` reads only `T`. -/
theorem reads {T : Finset I} {f : C(I → G, ℝ)} (h : ∀ i, i ∉ T → av ν i f = f) {z z' : I → G} (hz : ∀ i ∈ T, z i = z' i) : f z = f z' := by
  have key : ∀ S : Finset I, (∀ i ∈ S, i ∉ T) → f (S.piecewise z' z) = f z := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert j S _ ih =>
      intro hS
      rw [Finset.piecewise_insert, free_of_av (h j (hS j (by simp))), ih fun i hi => hS i (by simp [hi])]
  rw [← key Tᶜ fun i hi => Finset.mem_compl.1 hi]
  congr 1
  funext i
  by_cases hi : i ∈ T
  · rw [Finset.piecewise_eq_of_notMem _ _ _ (by simp [hi]), hz i hi]
  · rw [Finset.piecewise_eq_of_mem _ _ _ (Finset.mem_compl.2 hi)]

/-- If a symmetry moves one link of `T` freely and no other, there is no spin on it. -/
theorem zero_of_turn {T : Finset I} {f : C(I → G, ℝ)} (h : ∀ i, i ∉ T → av ν i f = f) {l : I} (hl : av ν l f = 0) (turn : ∀ z g, ∃ z', f z' = f z ∧ ∀ i ∈ T, z' i = update z l g i) : f = 0 := by
  have hF : Free l f := fun z g => by
    obtain ⟨z', h1, h2⟩ := turn z g
    rw [← h1]; exact (reads h h2).symm
  rw [← hl, av_of_free ν hF]

end turn

/-! ### The slice -/

/-- The links of the slice. -/
abbrev Lk (L : ℕ) : Type := SliceSite L × Fin 3

variable {L : ℕ}

/-- A gauge turn. -/
def rot (g : SliceSite L → G) : (Lk L → G) → Lk L → G := two (fun l => g l.1) fun l => (g (sliceShift l.1 l.2))⁻¹

theorem rot_apply (g : SliceSite L → G) (z : Lk L → G) (l : Lk L) : rot g z l = g l.1 * z l * (g (sliceShift l.1 l.2))⁻¹ := rfl

/-- Gauss's law. -/
def GaugeInv [NeZero L] (f : C(Lk L → G, ℝ)) : Prop := ∀ g z, f (rot g z) = f z

/-- The vertex `x` is an end of the link `l`. -/
def Meets (x : SliceSite L) (l : Lk L) : Prop := l.1 = x ∨ sliceShift l.1 l.2 = x

/-- The height of a site. -/
def ht (x : SliceSite L) : ZMod L := x 0 + x 1 + x 2

theorem ht_shift (x : SliceSite L) (i : Fin 3) : ht (sliceShift x i) = ht x + 1 := by
  unfold ht sliceShift
  fin_cases i <;> simp [Pi.single_apply] <;> ring

theorem cast_ne {n : ℕ} (h0 : 0 < n) (h : n < L) : ((n : ℕ) : ZMod L) ≠ 0 := fun e => by
  rw [ZMod.natCast_eq_zero_iff] at e
  exact absurd (Nat.le_of_dvd h0 e) (by omega)

theorem shift_ne (hL : 1 < L) (x : SliceSite L) (i : Fin 3) : sliceShift x i ≠ x := fun e => by
  have h1 := cast_ne (L := L) (n := 1) one_pos hL
  have h2 := ht_shift x i
  rw [e] at h2
  exact h1 (by push_cast; linear_combination -h2)

theorem shift_inj (hL : 1 < L) {x : SliceSite L} {i j : Fin 3} (h : sliceShift x i = sliceShift x j) : i = j := by
  by_contra hne
  have h1 := cast_ne (L := L) (n := 1) one_pos hL
  have h2 := congrFun (add_left_cancel h) i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h2
  exact h1 (by simpa using h2)

theorem ht_meets {x y : SliceSite L} {l : Lk L} (hx : Meets x l) (hy : Meets y l) (hne : x ≠ y) : ht y = ht x + 1 ∨ ht x = ht y + 1 := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact absurd (hx.symm.trans hy) hne
  · left; rw [← hx, ← hy, ht_shift]
  · right; rw [← hx, ← hy, ht_shift]
  · exact absurd (hx.symm.trans hy) hne

/-- Two links share at most one vertex. -/
theorem simple_links (hL : 2 < L) {x y : SliceSite L} {l m : Lk L} (hne : x ≠ y) (hxl : Meets x l) (hyl : Meets y l) (hxm : Meets x m) (hym : Meets y m) : m = l := by
  have h2 := cast_ne (L := L) (n := 2) two_pos hL
  have same : ∀ {a b : SliceSite L}, l.1 = a → sliceShift l.1 l.2 = b → m.1 = a → sliceShift m.1 m.2 = b → m = l := fun h1 h2 h3 h4 =>
    Prod.ext (h3.trans h1.symm) (shift_inj (by omega) (by rw [h4, h3, ← h1, h2] : sliceShift m.1 m.2 = sliceShift m.1 l.2))
  have opp : ∀ {a b : SliceSite L}, l.1 = a → sliceShift l.1 l.2 = b → m.1 = b → sliceShift m.1 m.2 = a → False := fun {a b} e1 e2 e3 e4 => by
    have a1 := ht_shift l.1 l.2
    have a2 := ht_shift m.1 m.2
    rw [e2, e1] at a1; rw [e4, e3] at a2
    exact h2 (by push_cast; linear_combination -a1 - a2)
  rcases hxl with hxl | hxl <;> rcases hyl with hyl | hyl
  · exact absurd (hxl.symm.trans hyl) hne
  · rcases hxm with hxm | hxm <;> rcases hym with hym | hym
    · exact absurd (hxm.symm.trans hym) hne
    · exact same hxl hyl hxm hym
    · exact (opp hxl hyl hym hxm).elim
    · exact absurd (hxm.symm.trans hym) hne
  · rcases hxm with hxm | hxm <;> rcases hym with hym | hym
    · exact absurd (hxm.symm.trans hym) hne
    · exact (opp hyl hxl hxm hym).elim
    · exact same hyl hxl hym hxm
    · exact absurd (hxm.symm.trans hym) hne
  · exact absurd (hxl.symm.trans hyl) hne

theorem other_end (hL : 1 < L) {x : SliceSite L} {l : Lk L} (h : Meets x l) : ∃ y, y ≠ x ∧ Meets y l := by
  rcases h with h | h
  · exact ⟨sliceShift l.1 l.2, by rw [← h]; exact shift_ne hL _ _, Or.inr rfl⟩
  · exact ⟨l.1, by rw [← h]; exact (shift_ne hL _ _).symm, Or.inl rfl⟩

/-- **Fewer than four links leave a free vertex.** -/
theorem exists_leaf (hL : 4 ≤ L) (T : Finset (Lk L)) (hT : T.Nonempty) (hc : T.card < 4) : ∃ x, ∃ l ∈ T, Meets x l ∧ ∀ m ∈ T, Meets x m → m = l := by
  by_contra hno
  push Not at hno
  obtain ⟨l0, h0⟩ := hT
  set a := l0.1
  set b := sliceShift l0.1 l0.2
  have hab : a ≠ b := (shift_ne (by omega) _ _).symm
  have a0 : Meets a l0 := Or.inl rfl
  have b0 : Meets b l0 := Or.inr rfl
  obtain ⟨l1, h1, a1, n1⟩ := hno a l0 h0 a0
  obtain ⟨l2, h2, b2, n2⟩ := hno b l0 h0 b0
  have n12 : l1 ≠ l2 := fun e => n1 (simple_links (by omega) hab a0 b0 a1 (e ▸ b2))
  have hall : ∀ m ∈ T, m = l0 ∨ m = l1 ∨ m = l2 := fun m hm => by
    have hs : ({l0, l1, l2} : Finset (Lk L)) ⊆ T := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl <;> assumption
    have h3 : ({l0, l1, l2} : Finset (Lk L)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [Ne.symm n1, Ne.symm n2]), Finset.card_insert_of_notMem (by simp [n12]), Finset.card_singleton]
    rw [← Finset.eq_of_subset_of_card_le hs (by omega)] at hm
    simpa using hm
  obtain ⟨c, hca, c1⟩ := other_end (by omega) a1
  obtain ⟨m, hm, cm, nm⟩ := hno c l1 h1 c1
  rcases hall m hm with rfl | rfl | rfl
  · exact n1 (simple_links (by omega) hca cm a0 c1 a1)
  · exact nm rfl
  · have hcb : c ≠ b := fun e => n1 (simple_links (by omega) hab a0 b0 a1 (e ▸ c1))
    have e1 := ht_shift l0.1 l0.2
    have k1 := cast_ne (L := L) (n := 1) one_pos (by omega)
    have k3 := cast_ne (L := L) (n := 3) (by norm_num) (by omega)
    change ht b = ht a + 1 at e1
    push_cast at k1 k3
    rcases ht_meets c1 a1 hca with e2 | e2 <;> rcases ht_meets cm b2 hcb with e3 | e3
    · exact k1 (by linear_combination e3 - e2 - e1)
    · exact k3 (by linear_combination -e1 - e2 - e3)
    · exact k1 (by linear_combination e1 - e2 - e3)
    · exact k1 (by linear_combination e2 - e3 - e1)

variable [NeZero L]

theorem rot_other {T : Finset (Lk L)} {x : SliceSite L} {l : Lk L} (hu : ∀ m ∈ T, Meets x m → m = l) (h : G) (z : Lk L → G) {m : Lk L} (hm : m ∈ T) (hml : m ≠ l) : rot (update 1 x h) z m = z m := by
  have hn : ¬ Meets x m := fun e => hml (hu m hm e)
  unfold Meets at hn
  push Not at hn
  rw [rot_apply, update_of_ne hn.1, update_of_ne hn.2]
  simp

/-- **A spin line cannot end.** -/
theorem leaf_zero (hL : 1 < L) {T : Finset (Lk L)} {f : C(Lk L → G, ℝ)} (hg : GaugeInv f) (h : ∀ i, i ∉ T → av ν i f = f) {x : SliceSite L} {l : Lk L} (hx : Meets x l) (hl : av ν l f = 0)
    (hu : ∀ m ∈ T, Meets x m → m = l) : f = 0 := by
  refine zero_of_turn h hl fun z g => ?_
  rcases hx with hx | hx
  · refine ⟨rot (update 1 x (g * (z l)⁻¹)) z, hg _ _, fun m hm => ?_⟩
    by_cases hml : m = l
    · subst hml
      have hs : sliceShift m.1 m.2 ≠ x := by rw [← hx]; exact shift_ne hL _ _
      rw [rot_apply, hx, update_self, update_self, ← hx] at *
      rw [update_of_ne (shift_ne hL _ _)]
      simp
    · rw [rot_other hu _ z hm hml, update_of_ne hml]
  · refine ⟨rot (update 1 x (g⁻¹ * z l)) z, hg _ _, fun m hm => ?_⟩
    by_cases hml : m = l
    · subst hml
      have hs : m.1 ≠ x := by rw [← hx]; exact (shift_ne hL _ _).symm
      rw [rot_apply, hx, update_self, update_self, update_of_ne hs]
      simp [mul_assoc]
    · rw [rot_other hu _ z hm hml, update_of_ne hml]

/-- A function with no spin anywhere is its mean. -/
theorem eq_mean {f : C(Lk L → G, ℝ)} (h : ∀ i, av ν i f = f) (z : Lk L → G) : f z = ∫ y, f y ∂pr ν (Lk L) := by
  have : ∀ y, f y = f z := fun y => reads (T := ∅) (fun i _ => h i) (by simp)
  simp only [this, integral_const, probReal_univ, one_smul]

theorem gaugeInv_av {f : C(Lk L → G, ℝ)} (hg : GaugeInv f) (i : Lk L) : GaugeInv (av ν i f) := fun g z => by
  have := av_two (ν := ν) (s := 1) (f := f) (a := fun l : Lk L => g l.1) (b := fun l => (g (sliceShift l.1 l.2))⁻¹) (fun z => by rw [one_mul]; exact hg g z) i z
  rwa [one_mul] at this

theorem gaugeInv_sub {f h : C(Lk L → G, ℝ)} (hf : GaugeInv f) (hh : GaugeInv h) : GaugeInv (f - h) := fun g z => by
  rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, hf, hh]

/-- **The lightest closed orbit has four links**: a gauge invariant function of mean zero pays `u⁴`, in every volume `L ≥ 4`. -/
theorem orbit_floor (hL : 4 ≤ L) {w : C(G, ℝ)} {u : ℝ} (hw : ∫ g, w g ∂ν = 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (h : One ν w u) {f : C(Lk L → G, ℝ)} (hg : GaugeInv f) (h0 : ∫ z, f z ∂pr ν (Lk L) = 0) :
    nrm ν (steps ν w Finset.univ.toList f) ≤ (u ^ 4) ^ 2 * nrm ν f := by
  refine count_links hw hu0 hu1 h (fun f => GaugeInv f ∧ ∫ z, f z ∂pr ν (Lk L) = 0) (fun i f hf => ⟨gaugeInv_av hf.1 i, by rw [integral_av, hf.2]⟩)
    (fun i f hf => ⟨gaugeInv_sub hf.1 (gaugeInv_av hf.1 i), ?_⟩) 4 (fun T hT f hf a b => ?_) f ⟨hg, h0⟩
  · show ∫ z, (f z - av ν i f z) ∂pr ν (Lk L) = 0
    rw [integral_sub (int_c ν f.continuous) (int_c ν (av ν i f).continuous), integral_av, sub_self]
  · rcases T.eq_empty_or_nonempty with rfl | hne
    · ext z
      rw [eq_mean (fun i => a i (by simp)) z, hf.2]; rfl
    · obtain ⟨x, l, hl, hx, hu⟩ := exists_leaf hL T hne hT
      exact leaf_zero (by omega) hf.1 a hx (b l hl) hu

/-! ### The twist -/

/-- The centre element `ζ` on the links that cross the plane `x₀ = 0`. -/
def flip (ζ : G) : (Lk L → G) → Lk L → G := two (fun l => if l.2 = 0 ∧ l.1 0 = 0 then ζ else 1) 1

/-- The turn by `ζ⁻¹` on the layers `1, …, a`. -/
def layers (ζ : G) (a : ZMod L) (x : SliceSite L) : G := if 1 ≤ (x 0).val ∧ (x 0).val ≤ a.val then ζ⁻¹ else 1

theorem shift_zero_self (x : SliceSite L) : sliceShift x 0 0 = x 0 + 1 := by simp [sliceShift]

theorem shift_zero_of_ne (x : SliceSite L) {i : Fin 3} (hi : i ≠ 0) : sliceShift x i 0 = x 0 := by simp [sliceShift, Pi.single_apply, Ne.symm hi]

/-- Off the layer `a` the flip is a gauge turn. -/
theorem flip_eq_rot {ζ : G} (hζ : ∀ g, ζ * g = g * ζ) (a : ZMod L) (z : Lk L → G) (l : Lk L) (hl : l.2 = 0 → l.1 0 ≠ a) : flip ζ z l = rot (layers ζ a) z l := by
  obtain ⟨x, i⟩ := l
  rw [rot_apply]
  show (if i = 0 ∧ x 0 = 0 then ζ else 1) * z (x, i) * 1 = layers ζ a x * z (x, i) * (layers ζ a (sliceShift x i))⁻¹
  by_cases hi : i = 0
  · subst hi
    have hne : x 0 ≠ a := hl rfl
    have hval : (x 0).val ≠ a.val := fun e => hne (ZMod.val_injective L e)
    have hlt := ZMod.val_lt (x 0)
    have hal := ZMod.val_lt a
    unfold layers
    rw [shift_zero_self]
    by_cases h0 : x 0 = 0
    · have ha : a.val ≠ 0 := fun e => hval (by rw [h0, e]; exact ZMod.val_zero)
      have h1 : (x 0 + 1).val = 1 := by
        rw [h0, zero_add]; exact ZMod.val_one'' (by omega)
      rw [h1, h0, ZMod.val_zero, if_pos ⟨rfl, rfl⟩, if_neg (by omega), if_pos (by omega), hζ]
      simp
    · have h0' : (x 0).val ≠ 0 := fun e => h0 ((ZMod.val_eq_zero _).1 e)
      rw [if_neg (by simp [h0])]
      by_cases hc : (x 0).val + 1 = L
      · have h1 : (x 0 + 1).val = 0 := by
          rw [ZMod.val_add, ZMod.val_one'' (by omega), hc, Nat.mod_self]
        rw [h1, if_neg (by omega), if_neg (by omega)]; simp
      · have h1 : (x 0 + 1).val = (x 0).val + 1 := by
          rw [ZMod.val_add, ZMod.val_one'' (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1]
        by_cases hle : (x 0).val ≤ a.val
        · rw [if_pos (by omega), if_pos (by omega), inv_inv, one_mul, mul_one, mul_assoc, ← hζ, inv_mul_cancel_left]
        · rw [if_neg (by omega), if_neg (by omega)]; simp
  · have h1 : layers ζ a (sliceShift x i) = layers ζ a x := by unfold layers; rw [shift_zero_of_ne x hi]
    have hc : layers ζ a x * z (x, i) = z (x, i) * layers ζ a x := by
      unfold layers
      split_ifs
      · rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hζ, mul_inv_cancel_right]
      · simp
    rw [h1, hc, mul_inv_cancel_right, if_neg (by simp [hi])]; simp

/-- **A twist carries spin through every layer**: what the flip multiplies by `s ≠ 1` pays `u^L`. -/
theorem twist_floor {w : C(G, ℝ)} {u : ℝ} (hw : ∫ g, w g ∂ν = 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (h : One ν w u) {ζ : G} (hζ : ∀ g, ζ * g = g * ζ) {s : ℝ} (hs : s ≠ 1) {f : C(Lk L → G, ℝ)} (hg : GaugeInv f)
    (hf : ∀ z, f (flip ζ z) = s * f z) : nrm ν (steps ν w Finset.univ.toList f) ≤ (u ^ L) ^ 2 * nrm ν f := by
  refine count_links hw hu0 hu1 h (fun f => GaugeInv f ∧ ∀ z, f (flip ζ z) = s * f z) (fun i f hf => ⟨gaugeInv_av hf.1 i, av_two hf.2 i⟩)
    (fun i f hf => ⟨gaugeInv_sub hf.1 (gaugeInv_av hf.1 i), fun z => ?_⟩) L (fun T hT f hf a _ => ?_) f ⟨hg, hf⟩
  · rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, hf.2, show av ν i f (flip ζ z) = s * av ν i f z from av_two hf.2 i z]; ring
  · obtain ⟨c, hc⟩ : ∃ c : ZMod L, c ∉ T.image fun l : Lk L => l.1 0 := by
      by_contra hno
      push Not at hno
      have h1 : (Finset.univ : Finset (ZMod L)).card ≤ (T.image fun l : Lk L => l.1 0).card := Finset.card_le_card fun c _ => hno c
      rw [Finset.card_univ, ZMod.card] at h1
      exact absurd (h1.trans Finset.card_image_le) (by omega)
    ext z
    have e : f (flip ζ z) = f (rot (layers ζ c) z) := reads a fun l hl => flip_eq_rot hζ c z l fun _ e => hc (Finset.mem_image.2 ⟨l, hl, e⟩)
    rw [hf.2, hf.1] at e
    show f z = 0
    have : (s - 1) * f z = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hs)

end RH.PrimeOrbits

end
