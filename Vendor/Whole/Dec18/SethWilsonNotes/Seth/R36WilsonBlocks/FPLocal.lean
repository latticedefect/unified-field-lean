import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPFiber
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.FPGauge

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory StatementsV3 R35.Spokes R35.Cut YMIRBasin.ConcreteLink
open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L


/-- A test on two internal rims, with the exterior held fixed. -/
def Frozen (β : ℝ) (A B : Finset (Link L)) (c : ℝ) : Prop :=
  ∀ (x : Ω) (U V : C(Ω, ℝ)), Supports (rim A B ∩ (A ∪ B)) U →
    Supports (rim B A ∩ (A ∪ B)) V → Quiet B U → Quiet A V →
    refresh (A ∪ B) (U * mass β) x = 0 → refresh (A ∪ B) (V * mass β) x = 0 →
    deficit β (A ∪ B) c U V x ≤ 0

omit [NeZero L] in
theorem pin_same (S : Finset (Link L)) (x : Ω) (F : C(Ω, ℝ)) (u : Ω) :
    pin S x F (splice S x u) = F (splice S x u) := by
  change F (splice S x (splice S x u)) = _
  apply congrArg F
  funext z d
  by_cases h : (z,d) ∈ S <;> simp [splice, h]

theorem frozen_bound (d : Fin 4) (β : ℝ) (A B : Finset (Link L)) {c : ℝ}
    (ht : Frozen β A B c) (U V : C(Ω, ℝ))
    (hu : Supports (rim A B) U) (hv : Supports (rim B A) V)
    (hu0 : CenteredOff d β (A ∪ B) U) (hv0 : CenteredOff d β (A ∪ B) V)
    (qu : Quiet B U) (qv : Quiet A V) :
    2 * ⟪physical d β U, physical d β V⟫ ≤ c * (‖physical d β U‖^2 + ‖physical d β V‖^2) := by
  let S := A ∪ B
  apply of_fiber_bound d β S c U V
  intro x
  have hu' := (fiber_congr β S x (pin_same S x U)).trans ((centered_iff d β S U).mp hu0 x)
  have hv' := (fiber_congr β S x (pin_same S x V)).trans ((centered_iff d β S V).mp hv0 x)
  rw [← deficit_congr β S c x (pin_same S x U) (pin_same S x V)]
  exact ht x _ _ (pin_support S _ x U hu) (pin_support S _ x V hv)
    (quiet_pin S B x U Finset.subset_union_right qu)
    (quiet_pin S A x V Finset.subset_union_left qv) hu' hv'

/-- A gauge-odd channel has identically zero signed cross contribution at
every exterior, without any assumption of mixing or of centering. -/
theorem odd_cancel (β : ℝ) (S B : Finset (Link L)) (hB : B ⊆ S)
    (g : LatticeSite L → SUN 2) (hg : FixOff B g) (U V : C(Ω, ℝ))
    (hu : ∀ z, U (gaugeTransform g z) = -U z) (hv : Supports Bᶜ V) (x : Ω) :
    refresh S ((U * V) * mass β) x = 0 := by
  let f := fun u => U (splice S x u) * V (splice S x u) * mass β (splice S x u)
  have eq (u : Ω) : splice S x (gaugeTransform g u) = gaugeTransform g (splice S x u) := by
    funext z d
    by_cases h : (z,d) ∈ S
    · simp only [splice, gaugeTransform, if_pos h]
    · rw [hg (splice S x u) (z,d) (Finset.mem_compl.mpr fun hb => h (hB hb))]
      simp only [splice, if_neg h]
  have hm (v : Ω) : mass β (gaugeTransform g v) = mass β v := by
    change Real.exp (-wilsonAction 2 L β (gaugeTransform g v)) = Real.exp (-wilsonAction 2 L β v)
    rw [wilsonAction_gaugeTransform]
  have hs : (fun u => f (gaugeEquiv 2 L g u)) = fun u => -f u := by
    funext u
    unfold f
    rw [gaugeEquiv_apply, eq, hu, quiet_of_off hv g hg, hm, neg_mul, neg_mul]
  have he := (measurePreserving_gaugeTransform 2 L g).integral_comp' (f := gaugeEquiv 2 L g) f
  rw [hs, integral_neg] at he
  change (∫ u, f u ∂H) = 0
  linarith only [he]


section
variable {n h : ℕ} [NeZero (n*h)]

/-- Gauge action at a single lattice site. -/
def siteGauge (z : LatticeSite L) (a : SUN 2) (p : LatticeSite L) : SUN 2 :=
  if p = z then a else 1

/-- Outgoing links are based at z. Incoming links start on the same
layer or one layer earlier, including across the periodic seam. -/
theorem fixOff_site (d : Fin 4) (i : Fin n) (z : LatticeSite (n*h)) (a : SUN 2)
    (hz : Hits h i (z d)) (hp : Hits h i (z d - 1)) :
    FixOff (mask (h := h) d i) (siteGauge z a) := by
  rintro x ⟨p, c⟩ hk
  have hn : ¬ Hits h i (p d) := fun hh =>
    Finset.mem_compl.mp hk ((mem_mask d i (p, c)).mpr hh)
  have h₀ : p ≠ z := by rintro rfl; exact hn hz
  have h₁ : latticeShift p c ≠ z := by
    rintro rfl
    apply hn
    by_cases he : d = c
    · subst c
      simpa only [latticeShift, Pi.add_apply, Pi.single_eq_same, add_sub_cancel_right] using hp
    · simpa only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne he, add_zero] using hz
  simp [gaugeTransform, siteGauge, h₀, h₁]

theorem fixOff_offset (d : Fin 4) (i : Fin n) (a : SUN 2) (r : ℕ)
    (hr : 0 < r) (hb : r < 2*h - 1) :
    FixOff (mask (h := h) d i)
      (siteGauge (Pi.single d ((i.val*h+r : ℕ) : ZMod (n*h))) a) := by
  apply fixOff_site
  · rw [Pi.single_eq_same]
    exact ⟨r, hb, rfl⟩
  · rw [Pi.single_eq_same]
    refine ⟨r-1, by omega, ?_⟩
    rw [eq_sub_iff_add_eq, ← Nat.cast_succ, show (i.val*h+(r-1)).succ = i.val*h+r by omega]

theorem fixOff_first (d : Fin 4) (i : Fin n) (a : SUN 2) (hh : 2 ≤ h) :
    FixOff (mask (h := h) d i)
      (siteGauge (Pi.single d ((i.val*h+1 : ℕ) : ZMod (n*h))) a) :=
  fixOff_offset d i a 1 (by omega) (by omega)

/-- The first layer of the next stride still has a full star in this mask. -/
theorem fixOff_stride (d : Fin 4) (i : Fin n) (a : SUN 2) (hh : 2 ≤ h) :
    FixOff (mask (h := h) d i)
      (siteGauge (Pi.single d ((i.val*h+h : ℕ) : ZMod (n*h))) a) :=
  fixOff_offset d i a h (by omega) (by omega)

end


/-- A temporal link on the internal rim starts outside the first mask.
Its plaquette meets that mask on the next time layer. -/
theorem time_cross {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (i j : Fin n)
    (x : LatticeSite (n*h))
    (hx : (x,d) ∈ rim (mask (h := h) d i) (mask (h := h) d j) ∩
      (mask (h := h) d i ∪ mask (h := h) d j)) : Hits h i (x d + 1) := by
  obtain ⟨hr, hu⟩ := Finset.mem_inter.mp hx
  unfold rim at hr
  rcases Finset.mem_union.mp hr with ho | hi
  · exact (Finset.mem_compl.mp ho hu).elim
  obtain ⟨hs, hp⟩ := Finset.mem_inter.mp hi
  have hout : ¬ Hits h i (x d) :=
    fun ht => (Finset.mem_sdiff.mp hs).2 ((mem_mask d i (x,d)).mpr ht)
  obtain ⟨⟨y, a, b⟩, hq, hk⟩ := Finset.mem_biUnion.mp hp
  unfold nearFaces at hq
  obtain ⟨hf, hnear⟩ := Finset.mem_filter.mp hq
  unfold faces at hf
  have hab : a < b := (Finset.mem_filter.mp hf).2
  have hxy : x d = y d := by
    change (x,d) ∈ plaqLinks y a b at hk
    simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hk
    rcases hk with ⟨he, _⟩ | ⟨he, hd⟩ | ⟨he, hd⟩ | ⟨he, _⟩
    · exact congrFun he d
    · rw [he, hd]
      simp only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne hab.ne', add_zero]
    · rw [he, hd]
      simp only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne hab.ne, add_zero]
    · exact congrFun he d
  rw [hxy] at hout ⊢
  by_contra hnext
  have hshift (c : Fin 4) : ¬ Hits h i (latticeShift y c d) := by
    by_cases he : d = c
    · subst c
      simpa only [latticeShift, Pi.add_apply, Pi.single_eq_same] using hnext
    · simpa only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne he, add_zero] using hout
  apply hnear
  intro k hm
  rw [Finset.mem_compl, mem_mask]
  change k ∈ plaqLinks y a b at hm
  simp only [plaqLinks, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact hout
  · exact hshift a
  · exact hshift b
  · exact hout


/-- On entering one block, the next layer still belongs to the other block. -/
theorem hits_next {n h : ℕ} [NeZero (n*h)] (hh : 2 ≤ h) (i j : Fin n)
    (t : ZMod (n*h)) (hj : Hits h j t) (hi : ¬Hits h i t)
    (hin : Hits h i (t + 1)) : Hits h j (t + 1) := by
  obtain ⟨a, ha, ea⟩ := hin
  have ha0 : a = 0 := by
    cases a with
    | zero => rfl
    | succ a =>
      rw [Nat.add_succ, Nat.cast_succ] at ea
      exact (hi ⟨a, by omega, add_right_cancel ea⟩).elim
  rw [ha0, Nat.add_zero] at ea
  obtain ⟨k, hk, ek⟩ := hj
  have he : ((j.val * h + (k + 1) : ℕ) : ZMod (n*h)) = t + 1 := by
    rw [← Nat.add_assoc, Nat.cast_add, Nat.cast_one, ek]
  refine ⟨k + 1, ?_, he⟩
  by_contra hb
  have hend : k + 1 + 1 = 2 * h := by omega
  have heq : ((j.val * h + 2 * h : ℕ) : ZMod (n*h)) =
      ((i.val * h + 1 : ℕ) : ZMod (n*h)) := by
    rw [← hend, ← Nat.add_assoc, Nat.cast_add, he, Nat.cast_add, ea]
  have hm := congrArg (ZMod.castHom (dvd_mul_left h n) (ZMod h)) heq
  simp only [map_natCast] at hm
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_self, mul_zero,
    zero_add] at hm
  exact (show h ≠ 1 by omega) (ZMod.one_eq_zero_iff.mp hm.symm)


section
variable {n h : ℕ} [NeZero (n*h)]

/-- A transformation supported on stars wholly inside j, with centres in i. -/
private theorem star_family (d : Fin 4) (i j : Fin n)
    (g : LatticeSite (n*h) → SUN 2)
    (hg : ∀ z, ¬(Hits h i (z d) ∧ Hits h j (z d) ∧ Hits h j (z d - 1)) → g z = 1) :
    FixOff (mask (h := h) d j) g := by
  rintro X ⟨p,b⟩ hk
  have hn : ¬ Hits h j (p d) := fun ht =>
    Finset.mem_compl.mp hk ((mem_mask d j (p,b)).mpr ht)
  have hp : g p = 1 := hg p (fun e => hn e.2.1)
  have he : g (latticeShift p b) = 1 := by
    apply hg
    rintro ⟨_, hs, ht⟩
    apply hn
    by_cases hb : d = b
    · subst b
      simpa only [latticeShift, Pi.add_apply, Pi.single_eq_same, add_sub_cancel_right] using ht
    · simpa only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne hb, add_zero] using hs
  simp [gaugeTransform, hp, he]

def spatialRim (d : Fin 4) (A B : Finset (Link L)) : Finset (Link L) :=
  (rim A B ∩ (A ∪ B)).filter fun k => k.2 ≠ d

/-- The field at each upper endpoint can be chosen independently. This
removes all temporal links from one internal rim at once, also at the seam. -/
theorem spatial_support (d : Fin 4) (i j : Fin n) (hh : 2 ≤ h)
    (U : C(LatticeConfig 2 (n*h), ℝ))
    (hu : Supports (rim (mask (h:=h) d i) (mask (h:=h) d j) ∩
      (mask (h:=h) d i ∪ mask (h:=h) d j)) U)
    (hq : Quiet (mask (h:=h) d j) U) :
    Supports (spatialRim d (mask (h:=h) d i) (mask (h:=h) d j)) U := by
  classical
  intro X Y hXY
  let C := fun z : LatticeSite (n*h) =>
    Hits h i (z d) ∧ Hits h j (z d) ∧ Hits h j (z d - 1)
  let g : LatticeSite (n*h) → SUN 2 := fun z =>
    if C z then (Y (z - Pi.single d 1) d)⁻¹ * X (z - Pi.single d 1) d else 1
  have hg := star_family d i j g (fun z hz => if_neg hz)
  rw [← hq g hg X]
  apply hu
  rintro ⟨p,b⟩ hk
  have ho : ¬ Hits h i (p d) := fun ht =>
    Finset.mem_compl.mp (rim_out _ _ (Finset.mem_inter.mp hk).1) ((mem_mask d i (p,b)).mpr ht)
  have hp : g p = 1 := if_neg (fun he : C p => ho he.1)
  change g p * X p b * (g (latticeShift p b))⁻¹ = Y p b
  rw [hp, one_mul]
  by_cases hb : d = b
  · subst b
    have hj : Hits h j (p d) := by
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hk).2 with ha | hb'
      · exact (ho ((mem_mask d i (p,d)).mp ha)).elim
      · exact (mem_mask d j (p,d)).mp hb'
    have ht := time_cross d i j p hk
    have hs : C (latticeShift p d) := by
      simp only [C, latticeShift, Pi.add_apply, Pi.single_eq_same, add_sub_cancel_right]
      exact ⟨ht, hits_next hh i j (p d) hj ho ht, hj⟩
    have he : g (latticeShift p d) = (Y p d)⁻¹ * X p d := by
      rw [show g (latticeShift p d) = _ from if_pos hs]
      simp only [latticeShift, add_sub_cancel_right]
    rw [he, mul_inv_rev, inv_inv, mul_inv_cancel_left]
  · have he : g (latticeShift p b) = 1 := by
      apply if_neg
      intro hc
      apply ho
      simpa only [latticeShift, Pi.add_apply, Pi.single_eq_of_ne hb, add_zero] using hc.1
    rw [he, inv_one, mul_one]
    exact hXY (p,b) (Finset.mem_filter.mpr ⟨hk, Ne.symm hb⟩)

end

/-- The only exterior links retained are ones on a plaquette meeting S.
Here S union its complement is the whole lattice. -/
def onCollar (S : Finset (Link L)) (x : Ω) : Ω :=
  splice (rim S Sᶜ) (fun _ _ => 1) x

theorem collar_mean (β : ℝ) (S : Finset (Link L)) (F : C(Ω, ℝ)) (hf : Supports S F)
    (x : Ω) : conditionalMean β S F (onCollar S x) = conditionalMean β S F x := by
  apply mean_rim β S Sᶜ F (by simpa only [compl_compl] using hf)
  rintro ⟨p,a⟩ ha
  change (p,a) ∈ rim S Sᶜ at ha
  simp only [onCollar, splice, if_pos ha]

theorem pinned_mass_pos (β : ℝ) (S : Finset (Link L)) (x : Ω) :
    0 < refresh S (mass β) x := by
  rw [mass_split β S, pull _ _ _ (far_support β S), ContinuousMap.mul_apply]
  exact mul_pos (Real.exp_pos _) (denom_pos β S x)

theorem collar_weight (β : ℝ) (S : Finset (Link L)) (F : C(Ω, ℝ)) (hf : Supports S F)
    (x : Ω) : refresh S (F * mass β) x =
      conditionalMean β S F (onCollar S x) * refresh S (mass β) x := by
  rw [collar_mean β S F hf, mean_fiber β S F, pull _ _ _ (mean_outside β S F),
    ContinuousMap.mul_apply]

def signedPair (β : ℝ) (S : Finset (Link L)) (c : ℝ) (U V : C(Ω, ℝ)) (x : Ω) : ℝ :=
  2 * conditionalMean β S (U * V) x -
      c * (conditionalMean β S (U * U) x + conditionalMean β S (V * V) x)

theorem collar_deficit (β : ℝ) (S : Finset (Link L)) (c : ℝ) (U V : C(Ω, ℝ))
    (hu : Supports S U) (hv : Supports S V) (x : Ω) :
    deficit β S c U V x = signedPair β S c U V (onCollar S x) * refresh S (mass β) x := by
  have prod {F G : C(Ω, ℝ)} (hf : Supports S F) (hg : Supports S G) :
      Supports S (F * G) :=
    fun y z he => congrArg₂ (· * ·) (hf y z he) (hg y z he)
  rw [deficit_apply, collar_weight β S _ (prod hu hv), collar_weight β S _ (prod hu hu),
    collar_weight β S _ (prod hv hv)]
  unfold signedPair
  ring

end R35.Block
