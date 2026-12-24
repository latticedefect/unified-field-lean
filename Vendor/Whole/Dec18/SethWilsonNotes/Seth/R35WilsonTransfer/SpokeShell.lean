import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeIncident
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeAvoid

set_option autoImplicit false
set_option maxHeartbeats 180000

open StatementsV3 R35.Cross YMCentre.StrongCoupling

noncomputable section
namespace R35.Spokes

variable {L : ℕ}

/-- Both time orientations for each of the six spatial spokes. -/
def mixedId (x : LatticeSite L) (v : V × Bool) : FaceId L :=
  (base x v.1.1.castSucc 3 v.1.2 v.2, v.1.1.castSucc, 3)

def mixed (x : LatticeSite L) : Finset (FaceId L) :=
  Finset.univ.image (mixedId x)

theorem mixed_injective (hL : 2 ≤ L) (x : LatticeSite L) : Function.Injective (mixedId x) := by
  rintro ⟨⟨i,b⟩,c⟩ ⟨⟨j,b'⟩,c'⟩ h
  have hi : i = j := Fin.ext (congrArg (fun p : FaceId L => p.2.1.val) h)
  subst j
  obtain ⟨rfl,rfl⟩ := base_inj hL x (i := i.castSucc) (j := 3)
    (by exact ne_of_lt i.isLt) (b := b) (c := c) (b' := b') (c' := c') (congrArg Prod.fst h)
  rfl

theorem mixed_card (hL : 2 ≤ L) (x : LatticeSite L) : (mixed x).card = 12 := by
  rw [mixed, Finset.card_image_of_injective _ (mixed_injective hL x)]
  decide

theorem mixed_bounds (hL : 2 ≤ L) {β : ℝ} (hβ : 0 ≤ β) (x : LatticeSite L)
    (U : LatticeConfig 2 L) :
    Real.exp (-(24 * β)) ≤ weight β (mixed x) U ∧ weight β (mixed x) U ≤ 1 := by
  have h := weight_bounds hβ (mixed x) U
  rw [mixed_card hL] at h
  convert h using 2
  push_cast
  ring_nf

variable [NeZero L]

def bulk (x : LatticeSite L) := faces L \ (oct.image (incident x))

def outside (x : LatticeSite L) := bulk x \ mixed x

theorem spatial_subset (x : LatticeSite L) : oct.image (incident x) ⊆ faces L := by
  intro p hp
  obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hp
  exact incident_mem x he

theorem mixed_subset (x : LatticeSite L) : mixed x ⊆ bulk x := by
  intro p hp
  obtain ⟨⟨⟨i,b⟩,c⟩,_,rfl⟩ := Finset.mem_image.mp hp
  refine Finset.mem_sdiff.mpr ⟨(faces_mem _).mpr i.isLt, ?_⟩
  intro he
  obtain ⟨e,_,he⟩ := Finset.mem_image.mp he
  have hv : (right e).1.val = 3 := congrArg (fun p : FaceId L => p.2.2.val) he
  exact (right e).1.isLt.ne hv

/-- For a positively ordered plaquette through x there are exactly two
possibilities, spatial on oct or mixed with time. -/
theorem outside_base {x y : LatticeSite L} {i j : Fin 4}
    (ho : (y,i,j) ∈ outside x) (b c : Bool) : y ≠ base x i j b c := by
  obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp ho
  obtain ⟨hf,hs⟩ := Finset.mem_sdiff.mp hm
  have hij : i < j := (faces_mem _).mp hf
  have hi : i.val < 3 := by omega
  intro he
  subst y
  by_cases hj : j.val < 3
  · let e : E := ((⟨i.val,hi⟩,b),(⟨j.val,hj⟩,c))
    exact hs (Finset.mem_image.mpr ⟨e,(mem_oct e).mpr hij,rfl⟩)
  · have he : j = 3 := by omega
    subst j
    exact hn (Finset.mem_image.mpr ⟨((⟨i.val,hi⟩,b),c), Finset.mem_univ _,rfl⟩)

theorem outside_hol (U : LatticeConfig 2 L) (x : LatticeSite L) (g : V → SUN 2)
    {p : FaceId L} (hp : p ∈ outside x) : hol (refill U x g) p = hol U p := by
  rcases p with ⟨y,i,j⟩
  exact hol_off U x g (outside_base hp false false) (outside_base hp true false)
    (outside_base hp false true) (outside_base hp true true)

theorem outside_weight (β : ℝ) (U : LatticeConfig 2 L) (x : LatticeSite L) (g : V → SUN 2) :
    weight β (outside x) (refill U x g) = weight β (outside x) U := by
  have he : (∑ p ∈ outside x, contribution (refill U x g) p) =
      ∑ p ∈ outside x, contribution U p := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [contribution, outside_hol U x g hp, contribution]
  rw [weight, he, weight]

end R35.Spokes
