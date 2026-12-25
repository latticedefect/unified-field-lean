import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.OddSteps
import Vendor.Whole.Dec24.NiemeierClasses.OtherCoset

/-!
# Neighbours of the nine code lattices along vectors with twelve odd coordinates

Tom, 2026-12-24 (the Niemeier job). The frame for the classes of the rank-24 table that `Matched.lean` leaves: a code
`maskGen 24 g`, a vector `v` with `v · v = 16 t` and twelve odd coordinates whose reduction is the codeword of the coefficient
mask `cv`, `off` the mask of its even places and `half` the mask of `v/2` there (`Step12`, a kernel check on 24 places).

* `mCount W v`, `cCount g off half`: the two numbers of `nbr_roots_twelve`, as kernel computations: the roots of the code
  lattice with `4 ∣ y · v`, and the coefficient masks whose codeword differs from `v/2` in exactly one even place.
* **`step12_roots`**: `r(1)` of the neighbour is `mCount W v + 2 cCount g off half`.
* `step12_goodLat`, `step12_plane`: the neighbour is even unimodular, and one lattice with the code lattice at rank 26.
* `codeW_ok`: the masks of `codeW c` are good, so its root list has no repeats (no comparison of vectors).
* `golayL`: `RH.LeechLattice.golayLeech` as bit masks; it has no word of weight 4.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.D16Rung RH.AbsoluteShtuka RH.OpenAIERH.Tensor RH.CodeLadder RH.PlaneJoins

/-- The data of a 2-step along `v` from the code lattice of `g`, `v` with twelve odd places. -/
def Step12 (g : Fin 12 → ℕ) (v : Fin 24 → ℤ) (cv off half : ℕ) : Prop :=
  (∀ i, redN 24 v i = maskWord 24 (spanMask 12 g cv) i) ∧ (16 : ℤ) ∣ ldot v v ∧
    (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ v i).card = 12 ∧ (∀ i : Fin 24, (off.testBit i = true ↔ (2 : ℤ) ∣ v i)) ∧
    ∀ i : Fin 24, (2 : ℤ) ∣ v i → bitZ half i = halfRed v i

instance (v : Fin 24 → ℤ) (i : Fin 24) (g : Fin 12 → ℕ) (cv : ℕ) :
    Decidable (redN 24 v i = maskWord 24 (spanMask 12 g cv) i) :=
  decidable_of_iff (((v i : ℤ) : ZMod 2) = maskWord 24 (spanMask 12 g cv) i) (by rw [redN_apply])

instance (g : Fin 12 → ℕ) (v : Fin 24 → ℤ) (cv off half : ℕ) : Decidable (Step12 g v cv off half) := by
  unfold Step12; infer_instance

/-- The roots of the code lattice that stay: those of the list with `4 ∣ y · v`. -/
def mCount (W : List ℕ) (v : Fin 24 → ℤ) : ℕ := ((rootList W).filter fun y => decide ((4 : ℤ) ∣ ldot y v)).length

/-- The coefficient masks whose codeword differs from `v/2` in exactly one even place. -/
def cCount (g : Fin 12 → ℕ) (off half : ℕ) : ℕ :=
  ((Finset.range (2 ^ 12)).filter fun c => popCount 24 ((spanMask 12 g c ^^^ half) &&& off) = 1).card

variable {g : Fin 12 → ℕ} {v : Fin 24 → ℤ} {cv off half : ℕ}

namespace Step12

theorem mem (h : Step12 g v cv off half) : v ∈ constrA (maskGen 24 g) := by
  show redN 24 v ∈ rowCode (maskGen 24 g)
  rw [funext h.1, maskWord_spanMask]
  exact LinearMap.mem_range.2 ⟨_, rfl⟩

theorem norm (h : Step12 g v cv off half) : ∃ t : ℤ, v ⬝ᵥ v = 16 * t := by
  rw [dot_eq_ldot]
  exact h.2.1

theorem exists_odd (h : Step12 g v cv off half) : ∃ i0, ¬ (2 : ℤ) ∣ v i0 := by
  obtain ⟨i, hi⟩ := Finset.card_pos.1 (by rw [h.2.2.1]; norm_num : 0 < (Finset.univ.filter fun i => ¬ (2 : ℤ) ∣ v i).card)
  exact ⟨i, (Finset.mem_filter.1 hi).2⟩

/-- **The neighbour is even unimodular.** -/
theorem goodLat (h : Step12 g v cv off half) (hT : TypeII (maskGen 24 g) 3) :
    GoodLatN (nbVN (latA (maskGen 24 g)) 2 (toQ 24 v)) := by
  obtain ⟨i0, hi0⟩ := h.exists_odd
  exact nbr_goodLat (goodLatN_latA hT) h.mem h.norm hi0

/-- **It is one lattice with the code lattice at rank 26.** -/
theorem plane (h : Step12 g v cv off half) (hT : TypeII (maskGen 24 g) 3) :
    IsIsomU (halfDot 24) (nbVN (latA (maskGen 24 g)) 2 (toQ 24 v)) (latA (maskGen 24 g)) := by
  obtain ⟨i0, hi0⟩ := h.exists_odd
  exact (nbr_plane (goodLatN_latA hT) h.mem h.norm hi0).2

/-- **Its number of roots.** -/
theorem roots (h : Step12 g v cv off half) (hT : TypeII (maskGen 24 g) 3) {W : List ℕ} (hW : MasksIn 12 g W)
    (hok : ∀ m ∈ W, OkWord m) (hnd : W.Nodup) (hlen : wcount (maskGen 24 g) 4 = W.length) :
    rL (nbVN (latA (maskGen 24 g)) 2 (toQ 24 v)) 1 = mCount W v + 2 * cCount g off half := by
  have hd : ∀ w ∈ rowCode (maskGen 24 g), 4 ∣ RH.CodeLadder.wt w := fun _ hw => doublyEven_of_rows _ hT.orth hT.rows hw
  have hR := constrA_roots_eq hT.inj hd (rootList W)
    (rootList_mem hW fun m hm s _ => signVec_norm (hok m hm) s) (rootList_nodup hok hnd) (by rw [length_rootList, hlen])
  rw [nbr_roots_twelve hT.inj hd h.mem h.norm h.2.2.1 _ (rootList_nodup hok hnd) hR,
    onePlace_count h.2.2.2.1 h.2.2.2.2]
  simp only [dot_eq_ldot]
  rfl

end Step12

/-! ## The codes -/

theorem codeW_ok : ∀ c, ∀ m ∈ codeW c, OkWord m := by decide +kernel

theorem codeW_nodup : ∀ c, (codeW c).Nodup := by decide +kernel

/-- **The count for the eight codes.** -/
theorem code_step_roots (c : Fin 8) (h : Step12 (codeM c) v cv off half) :
    rL (nbVN (latA (codeG c)) 2 (toQ 24 v)) 1 = mCount (codeW c) v + 2 * cCount (codeM c) off half :=
  h.roots (typeII_codeG c) (codeW_masksIn c) (codeW_ok c) (codeW_nodup c) (codeG_wcount4 c)

/-- The rows of `golayLeech` as bit masks. -/
def golayL : Fin 12 → ℕ := ![2641473, 1632322, 7873092, 12092488, 5293648, 15732480, 11184640, 6335584, 15790080, 13421568,
  12610240, 10053120]

theorem golayL_eq : maskGen 24 golayL = RH.LeechLattice.golayLeech := by decide +kernel

theorem typeII_golayL : TypeII (maskGen 24 golayL) 3 := by rw [golayL_eq]; exact typeII_golay

/-- **The count for the Golay code**, whose lattice has only the roots `±2eᵢ`. -/
theorem golay_step_roots (h : Step12 golayL v cv off half) :
    rL (nbVN (latA (maskGen 24 golayL)) 2 (toQ 24 v)) 1 = mCount [] v + 2 * cCount golayL off half := by
  refine h.roots typeII_golayL (fun m hm => by simp at hm) (fun m hm => by simp at hm) List.nodup_nil ?_
  rw [golayL_eq, RH.LeechLattice.golayLeech_wcount]
  decide

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.Step12.goodLat
#print axioms RH.NiemeierClasses.Step12.plane
#print axioms RH.NiemeierClasses.Step12.roots
#print axioms RH.NiemeierClasses.codeW_ok
#print axioms RH.NiemeierClasses.codeW_nodup
#print axioms RH.NiemeierClasses.code_step_roots
#print axioms RH.NiemeierClasses.golayL_eq
#print axioms RH.NiemeierClasses.golay_step_roots
