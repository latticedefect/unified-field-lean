import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.VCBands

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter R35.Block.Reflected StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
open YMCentre.Twist.ElectricRP
noncomputable section
namespace R35.Twist
namespace Chunk

variable {L : ℕ} [NeZero L]
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

def skipSite (z : LatticeSite L) (l : ℕ) : LatticeSite L :=
  z + Pi.single (1 : Fin 4) (l : ZMod L)

omit [NeZero L] in
theorem pt_skip (z : LatticeSite L) (t l i : ℕ) :
    pt (skipSite z l) t i = pt z t (l+i) := by
  funext d
  by_cases hd : d = 1
  · subst d
    simp only [pt, skipSite, Pi.add_apply, Pi.single_eq_same, Nat.cast_add]
    ac_rfl
  · simp only [pt, skipSite, Pi.add_apply, Pi.single_eq_of_ne hd, add_zero]

omit [NeZero L] in
theorem split_product (z : LatticeSite L) (t l m : ℕ) (u : Ω) :
    horizontal u z t (l+m) = horizontal u z t l * horizontal u (skipSite z l) t m := by
  induction m with
  | zero => simp [horizontal]
  | succ m ih =>
    rw [← Nat.add_assoc, horizontal, ih, horizontal,
      pt_skip, mul_assoc]

omit [NeZero L] in
theorem suffix_in (z : LatticeSite L) (t l m : ℕ) :
    runLinks (skipSite z l) t m ⊆ runLinks z t (l+m) := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  have hi' := Finset.mem_range.mp hi
  have h : edgeAt (skipSite z l) t i = edgeAt z t (l+i) := by rw [edgeAt, pt_skip]; rfl
  rw [h]
  exact edge_in z t (by omega)

omit [NeZero L] in
theorem separate (z : LatticeSite L) (t l m : ℕ) (hl : l+m ≤ L) (e : Link L)
    (he : e ∈ runLinks z t l) : e ∉ runLinks (skipSite z l) t m := by
  intro hf
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j,hj,h⟩ := Finset.mem_image.mp hf
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  rw [edgeAt, pt_skip] at h
  have := edge_inj z t (i:=l+j) (j:=i) (by omega) (by omega) h
  omega

/-- Even for a full circuit, each plaquette through a suffix edge misses
every prefix edge. No other exterior links have been removed. -/
theorem suffix_piece (β : ℝ) (z : LatticeSite L) (t l m : ℕ) (hl : l+m ≤ L) :
    Supports (runLinks z t l)ᶜ (piece β (nearFaces (runLinks (skipSite z l) t m))) := by
  apply piece_support
  intro q hq e he
  apply Finset.mem_compl.mpr
  intro hp
  apply (Finset.mem_filter.mp hq).2
  intro b hb
  apply Finset.mem_compl.mpr
  intro hs
  have hne : e ≠ b := fun h => separate z t l m hl e hp (h.symm ▸ hs)
  exact run_free z t (l+m) hl e (run_in z t (Nat.le_add_right l m) hp)
    b (suffix_in z t l m hs) hne ⟨q,(Finset.mem_filter.mp hq).1,he,hb⟩

def obs (z : LatticeSite L) (t m : ℕ) (f : C(Ω × SUN 2, ℝ)) (r : SUN 2) : C(Ω, ℝ) :=
  ⟨fun u => f (u,r * horizontal u z t m),
    f.continuous.comp (continuous_id.prodMk (continuous_const.mul (prefix_cont z t m)))⟩

omit [NeZero L] in
theorem keep_prefix (z : LatticeSite L) (t l m : ℕ) (hl : l+m ≤ L) (u v : Ω) :
    horizontal (splice (runLinks (skipSite z l) t m) u v) z t l = horizontal u z t l :=
  prefix_eq _ _ _ _ _ fun _ hi => if_neg (separate z t l m hl _ (edge_in z t hi))

omit [NeZero L] in
theorem read_suffix (z : LatticeSite L) (t m : ℕ) (u v : Ω) :
    horizontal (splice (runLinks z t m) u v) z t m = horizontal v z t m :=
  prefix_eq _ _ _ _ _ fun _ hi => if_pos (edge_in z t hi)

end Chunk
end R35.Twist
