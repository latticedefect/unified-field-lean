import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.PMWire

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

omit [NeZero L] in
theorem loop_cont (z : LatticeSite L) (t : ℕ) : Continuous (fun u : Ω => loop u z t) := by
  have h (s : ℕ) : Continuous (fun u : Ω => horizontal u z t s) := by
    induction s with
    | zero => exact continuous_const
    | succ s ih => exact ih.mul ((continuous_apply _).comp (continuous_apply _))
  exact h L

omit [NeZero L] in
private theorem prefix_away (z : LatticeSite L) (t : ℕ) (e : Link L) (x u : Ω)
    (s : ℕ) (h : ∀ k < s, (pt z t k, (1 : Fin 4)) ≠ e) :
    horizontal (splice {e} x u) z t s = horizontal x z t s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [horizontal, horizontal, ih (fun k hk => h k (by omega))]
    simp only [splice, Finset.mem_singleton, if_neg (h s (Nat.lt_succ_self _))]

omit [NeZero L] in
theorem loop_away (z : LatticeSite L) (t : ℕ) (e : Link L) (he : e ∉ strand z t) (x u : Ω) :
    loop (splice {e} x u) z t = loop x z t := by
  apply prefix_away z t e x u L
  intro k hk h
  exact he (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, h⟩)

omit [NeZero L] in
private theorem loop_factor (z : LatticeSite L) (t : ℕ) (e : Link L) (he : e ∈ strand z t)
    (x : Ω) : ∃ a b : SUN 2, ∀ u : Ω, loop (splice {e} x u) z t = a * u e.1 e.2 * b := by
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
  have hil := Finset.mem_range.mp hi
  have hne (k : ℕ) (hk : k < L) (hne : k ≠ i) :
      (pt z t k, (1 : Fin 4)) ≠ (pt z t i, 1) := by
    intro h
    have hp : pt z t k 1 = pt z t i 1 := congrArg (fun f : Link L => f.1 1) h
    simp only [pt, Pi.add_apply, Pi.single_eq_same] at hp
    have hv := congrArg ZMod.val (add_left_cancel hp)
    rw [ZMod.val_natCast_of_lt hk, ZMod.val_natCast_of_lt hil] at hv
    exact hne hv
  have htail (s : ℕ) (his : i < s) (hs : s ≤ L) :
      ∃ b : SUN 2, ∀ u : Ω, horizontal (splice {(pt z t i, 1)} x u) z t s =
        horizontal x z t i * u (pt z t i) 1 * b := by
    induction s with
    | zero => omega
    | succ s ih =>
      by_cases h : s = i
      · subst s
        refine ⟨1, fun u => ?_⟩
        rw [horizontal, prefix_away z t _ x u i (fun k hk => hne k (by omega) hk.ne)]
        simp [splice]
      obtain ⟨b,hb⟩ := ih (by omega) (by omega)
      refine ⟨b * x (pt z t s) 1, fun u => ?_⟩
      rw [horizontal, hb]
      simp only [splice, Finset.mem_singleton, if_neg (hne s (by omega) h), mul_assoc]
  exact ⟨horizontal x z t i, htail L hil le_rfl⟩

/-- Averaging a single link in a straight winding gives the normalized
SU(2) Haar law for the whole winding, for every fixed exterior. -/
theorem loop_haar (z : LatticeSite L) (t : ℕ) (e : Link L) (he : e ∈ strand z t)
    (F : C(SUN 2, ℝ)) (x : Ω) :
    (∫ u, F (loop (splice {e} x u) z t) ∂H) = ∫ g, F g ∂(sunHaar 2) := by
  obtain ⟨a,b,hab⟩ := loop_factor z t e he x
  have hsite : MeasurePreserving (fun u : Ω => u e.1) H
      (Measure.pi fun _ : Fin 4 => sunHaar 2) :=
    measurePreserving_eval
      (μ := fun _ : LatticeSite L => Measure.pi fun _ : Fin 4 => sunHaar 2) e.1
  have hlink : MeasurePreserving (fun u : Ω => u e.1 e.2) H (sunHaar 2) :=
    (measurePreserving_eval (μ := fun _ : Fin 4 => sunHaar 2) e.2).comp hsite
  let T := fun u : Ω => a * u e.1 e.2 * b
  have hp : MeasurePreserving T H (sunHaar 2) :=
    (measurePreserving_mul_right (sunHaar 2) b).comp
      ((measurePreserving_mul_left (sunHaar 2) a).comp hlink)
  simp_rw [hab]
  have hf : AEStronglyMeasurable F (Measure.map T H) := by
    rw [hp.map_eq]
    exact F.continuous.aestronglyMeasurable
  calc
    _ = ∫ g, F g ∂(Measure.map T H) := (integral_map hp.measurable.aemeasurable hf).symm
    _ = _ := by rw [hp.map_eq]

end R35.Twist

namespace R35.Twist
open YMCentre.Twist.ElectricRP

abbrev WindingIndex (L : ℕ) := Fin 3 × (ZMod L × ZMod L)

private def trackPerm (d : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap 1 d.succ

variable {L : ℕ}
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

def tracks (t : ZMod L) (i : WindingIndex L) : Finset (Link L) :=
  (strand (anchor t i.2) 0).image (axisLink (trackPerm i.1))

def circuit (t : ZMod L) (i : WindingIndex L) : C(Ω, SUN 2) :=
  ⟨fun x => loop (axisConfig (trackPerm i.1) x) (anchor t i.2) 0,
    (loop_cont (anchor t i.2) 0).comp (continuous_axis (trackPerm i.1))⟩

theorem tracks_card (t : ZMod L) (i : WindingIndex L) : (tracks t i).card = L := by
  rw [tracks, Finset.card_image_of_injective _ (axisLink (L:=L) (trackPerm i.1)).injective,
    strand_card]

private theorem tracks_dir (t : ZMod L) (i : WindingIndex L) (e : Link L)
    (he : e ∈ tracks t i) : e.2 = i.1.succ := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  change trackPerm i.1 1 = i.1.succ
  simp [trackPerm]

theorem tracks_spatial (t : ZMod L) (i : WindingIndex L) (e : Link L)
    (he : e ∈ tracks t i) : e.1 0 = t ∧ e.2 ≠ 0 := by
  refine ⟨?_, by rw [tracks_dir t i e he]; exact Fin.succ_ne_zero _⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  have ht (d : Fin 3) : trackPerm d 0 = 0 := by fin_cases d <;> decide
  have hp := axisSite_apply_perm (trackPerm i.1) (pt (anchor t i.2) 0 k) 0
  rw [ht] at hp
  refine hp.trans ?_
  simpa only [pt, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0:Fin 4) ≠ 1),
    Nat.cast_zero, add_zero] using (show anchor t i.2 0 = t from rfl)

theorem tracks_unique (t : ZMod L) (i j : WindingIndex L) (e : Link L)
    (hi : e ∈ tracks t i) (hj : e ∈ tracks t j) : i = j := by
  have hd : i.1 = j.1 := by
    have hv := congrArg Fin.val ((tracks_dir t i e hi).symm.trans (tracks_dir t j e hj))
    exact Fin.ext (Nat.succ.inj hv)
  obtain ⟨a,ha,hae⟩ := Finset.mem_image.mp hi
  obtain ⟨b,hb,hbe⟩ := Finset.mem_image.mp hj
  change axisLink (trackPerm i.1) a = e at hae
  rw [hd] at hae
  have hab := (axisLink (trackPerm j.1)).injective (hae.trans hbe.symm)
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hb
  have he : pt (anchor t i.2) 0 k = pt (anchor t j.2) 0 m := congrArg Prod.fst hab
  refine Prod.ext hd (Prod.ext ?_ ?_)
  · have h := congrFun he 2
    simp only [pt, Pi.add_apply, Pi.single_eq_of_ne (by decide : (2:Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2:Fin 4) ≠ 1), add_zero] at h
    exact h
  · have h := congrFun he 3
    simp only [pt, Pi.add_apply, Pi.single_eq_of_ne (by decide : (3:Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (3:Fin 4) ≠ 1), add_zero] at h
    exact h

theorem circuit_support (t : ZMod L) (i : WindingIndex L) (x y : Ω)
    (h : ∀ e ∈ tracks t i, x e.1 e.2 = y e.1 e.2) : circuit t i x = circuit t i y := by
  let σ := trackPerm i.1
  let z := anchor t i.2
  have hx (s : ℕ) (hs : s ≤ L) :
      horizontal (axisConfig σ x) z 0 s = horizontal (axisConfig σ y) z 0 s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      have hk : (pt z 0 s, (1 : Fin 4)) ∈ strand z 0 :=
        Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr hs, rfl⟩
      have hh : axisConfig σ x (pt z 0 s) 1 = axisConfig σ y (pt z 0 s) 1 :=
        h _ (Finset.mem_image_of_mem (axisLink σ) hk)
      rw [horizontal, horizontal, ih (by omega), hh]
  exact hx L le_rfl

variable [NeZero L]

theorem tracks_separated (t : ZMod L) (i : WindingIndex L) :
    ∀ e ∈ tracks t i, ∀ f ∈ tracks t i, e ≠ f → ¬ coface e f := by
  intro e he f hf hne
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hr
  rintro ⟨⟨y,a,b⟩, hq, hek, hfm⟩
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
  let σ := trackPerm i.1
  let z := anchor t i.2
  have heq := (hpos (axisSite σ (pt z 0 k)) (σ 1) hek).trans
    (hpos (axisSite σ (pt z 0 m)) (σ 1) hfm).symm
  rw [axisSite_apply_perm, axisSite_apply_perm] at heq
  simp only [pt, Pi.add_apply, Pi.single_eq_same] at heq
  have hk : (k : ZMod L) = (m : ZMod L) := add_left_cancel heq
  apply hne
  simp only [pt, hk]

theorem circuit_haar (t : ZMod L) (i : WindingIndex L) (e : Link L)
    (he : e ∈ tracks t i) (F : C(SUN 2, ℝ)) (x : Ω) :
    (∫ u, F (circuit t i (splice {e} x u)) ∂H) = ∫ g, F g ∂(sunHaar 2) := by
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
  let σ := trackPerm i.1
  let z := anchor t i.2
  have hsp (u : Ω) : axisConfig σ (splice {axisLink σ a} x u) =
      splice {a} (axisConfig σ x) (axisConfig σ u) := by
    funext v d
    have eq : (axisSite σ v, σ d) = axisLink σ a ↔ (v,d) = a :=
      by
        change axisLink σ (v,d) = axisLink σ a ↔ (v,d) = a
        exact (axisLink σ).injective.eq_iff
    simp only [axisConfig, splice, Finset.mem_singleton, eq]
  change (∫ u, F (loop (axisConfig σ (splice {axisLink σ a} x u)) z 0) ∂H) = _
  simp_rw [hsp]
  have hc : Continuous (fun u : Ω => F (loop (splice {a} (axisConfig σ x) u) z 0)) :=
    (pin {a} (axisConfig σ x) (F.comp ⟨_, loop_cont z 0⟩)).continuous
  exact (integral_axisConfig 2 L σ _ hc).trans (loop_haar z 0 a ha F (axisConfig σ x))

end R35.Twist
