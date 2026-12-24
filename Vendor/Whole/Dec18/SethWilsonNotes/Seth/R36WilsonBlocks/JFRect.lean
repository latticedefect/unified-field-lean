import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.JFData

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ} [NeZero L]

def rectRoute (z : LatticeSite L) (m d : ℕ) : Route L :=
  ⟨z, 0, m, backPath z 0 m d⟩

private theorem rect_other (z w : LatticeSite L) (m k d : ℕ)
    (hb : z 2 ≠ w 2) (ht : z 2 ≠ w 2 + (d : ZMod L)) :
    Avoids (runLinks z 0 m) (rectRoute w k d).value := by
  intro u v h
  have side (p : LatticeSite L) (s : ℕ) : tran u p s = tran v p s := by
    induction s with
    | zero => rfl
    | succ s ih =>
      have hu : u (tp p s) 2 = v (tp p s) 2 := by
        apply h (tp p s, 2)
        intro he
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
        exact (by decide : (1 : Fin 4) ≠ 2) (congrArg Prod.snd hj)
      rw [tran, tran, ih, hu]
  have rail (p : LatticeSite L) (hp : z 2 ≠ p 2) :
      horizontal u p 0 k = horizontal v p 0 k := by
    apply prefix_eq
    intro i _
    apply h (pt p 0 i, 1)
    intro he
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp he
    have hx : pt z 0 j 2 = pt p 0 i 2 := congrArg (fun e : Link L => e.1 2) hj
    apply hp
    simpa only [pt, Pi.add_apply, Pi.single_eq_of_ne (by decide : (2:Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2:Fin 4) ≠ 1), add_zero] using hx
  have htop : z 2 ≠ tp w d 2 := by
    simpa only [tp, Pi.add_apply, Pi.single_eq_same] using ht
  change horizontal u w 0 k * backPath w 0 k d u =
    horizontal v w 0 k * backPath w 0 k d v
  simp only [backPath, ContinuousMap.coe_mk, rail w hb, rail (tp w d) htop, side]

/-- Each rectangle has a free lower side that misses every other
rectangle. The upper sides and transverse segments may overlap. -/
theorem rect_valid {ι : Type} (S : Finset (Link L)) (z : ι → LatticeSite L) (m d : ι → ℕ)
    (hm : ∀ i, 4 ≤ m i) (hl : ∀ i, m i ≤ L)
    (hd : ∀ i, 0 < d i) (hd' : ∀ i, d i < L)
    (hs : ∀ i, runLinks (z i) 0 (m i) ⊆ S)
    (hsep : ∀ i j, j ≠ i → z i 2 ≠ z j 2 ∧ z i 2 ≠ z j 2 + (d j : ZMod L)) :
    Valid S (fun i => rectRoute (z i) (m i) (d i)) := by
  refine ⟨hm, hl, hs, ?_, ?_⟩
  · intro i
    exact backPath_fixed (z i) 0 (m i) (d i) (hd i) (hd' i)
  · intro i j hji
    exact rect_other (z i) (z j) (m i) (m j) (d j) (hsep i j hji).1 (hsep i j hji).2


omit [NeZero L] in
theorem end_plaquette (z : LatticeSite L) (m : ℕ) (u : LatticeConfig 2 L) :
    (rectangle z 0 m 1 u)⁻¹ * rectangle z 0 (m+1) 1 u =
      (backPath z 0 m 1 u)⁻¹ * plaquetteHolonomy u (pt z 0 m) 1 2 * backPath z 0 m 1 u := by
  have htop : latticeShift (pt z 0 m) 2 = pt (tp z 1) 0 m := by
    simp only [pt, tp, latticeShift, Nat.cast_zero, Nat.cast_one, Pi.single_zero, add_zero]
    exact add_right_comm _ _ _
  have htran (v : LatticeSite L) : tran u v 1 = u v 2 := by simp [tran, tp]
  simp only [rectangle, transport, backPath, ContinuousMap.coe_mk, horizontal, htran,
    plaquetteHolonomy, pt_space, htop]
  group

omit [NeZero L] in
theorem end_phase (z : LatticeSite L) (m : ℕ) (u : LatticeConfig 2 L) :
    phase ((rectangle z 0 m 1 u)⁻¹ * rectangle z 0 (m+1) 1 u) =
      phase (plaquetteHolonomy u (pt z 0 m) 1 2) := by
  rw [end_plaquette]
  simpa only [inv_inv] using
    phase_conj (backPath z 0 m 1 u)⁻¹ (plaquetteHolonomy u (pt z 0 m) 1 2)

omit [NeZero L] in
theorem end_avoids (z : LatticeSite L) (m : ℕ) (hm : 4 ≤ m) (hl : m < L) :
    Avoids (runLinks z 0 m) (fun u => (rectangle z 0 m 1 u)⁻¹ * rectangle z 0 (m+1) 1 u) := by
  intro u v huv
  have hb := backPath_fixed z 0 m 1 (by omega) (by omega) u v huv
  have hc := backPath_fixed z 0 (m+1) 1 (by omega) (by omega) u v
    (fun e he => huv e (fun h => he (run_in z 0 (Nat.le_succ m) h)))
  have he : u (pt z 0 m) 1 = v (pt z 0 m) 1 := by
    apply huv (edgeAt z 0 m)
    intro h
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp h
    have hkm := Finset.mem_range.mp hk
    exact hkm.ne (edge_inj z 0 (hkm.trans hl) hl he)
  simp only [rectangle, transport, ContinuousMap.coe_mk, horizontal, hb, hc, he]
  group


end R35.Twist
