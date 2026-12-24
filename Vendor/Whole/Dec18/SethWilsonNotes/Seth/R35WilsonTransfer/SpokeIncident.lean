import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R35WilsonTransfer.SpokeBase
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35Crossings.CrossProfile

set_option autoImplicit false
set_option maxHeartbeats 180000

open StatementsV3 R35.Cross YMCentre.StrongCoupling

noncomputable section
namespace R35.Spokes

variable {L : ℕ}

/-- The lower corner for a square through x, with true denoting a negative
step along that axis. The second axis can also be temporal. -/
def base (x : LatticeSite L) (i j : Fin 4) (b c : Bool) : LatticeSite L :=
  if c then shiftBack (if b then shiftBack x i else x) j else (if b then shiftBack x i else x)

theorem back_coord_ne (hL : 2 ≤ L) (x : LatticeSite L) (i : Fin 4) : x i - 1 ≠ x i := by
  intro h
  apply shiftBack_ne_self hL x i
  funext j
  by_cases hij : j = i
  · subst j
    simpa [shiftBack] using h
  · simp [shiftBack, Pi.single_eq_of_ne hij]

private theorem sign_inj (hL : 2 ≤ L) (x : LatticeSite L) (i : Fin 4) {b c : Bool}
    (h : (if b then x i - 1 else x i) = (if c then x i - 1 else x i)) : b = c := by
  cases b <;> cases c <;> simp_all [back_coord_ne hL x i, (back_coord_ne hL x i).symm]

theorem base_inj (hL : 2 ≤ L) (x : LatticeSite L) {i j : Fin 4} (hij : i ≠ j)
    {b c b' c' : Bool} (h : base x i j b c = base x i j b' c') :
    b = b' ∧ c = c' := by
  have h₁ (s t : Bool) : base x i j s t i = if s then x i - 1 else x i := by
    cases s <;> cases t <;> simp [base, shiftBack, Pi.single_eq_of_ne hij]
  have h₂ (s t : Bool) : base x i j s t j = if t then x j - 1 else x j := by
    cases s <;> cases t <;> simp [base, shiftBack, Pi.single_eq_of_ne hij.symm]
  constructor
  · apply sign_inj hL x i
    rw [← h₁ b c, ← h₁ b' c', h]
  · apply sign_inj hL x j
    rw [← h₂ b c, ← h₂ b' c', h]

/-- Each octahedron edge indexes a genuine, positively ordered spatial
plaquette through x. Its vertices are two of the six outward spokes. -/
def incident (x : LatticeSite L) (e : E) : FaceId L :=
  (base x (left e).1.castSucc (right e).1.castSucc (left e).2 (right e).2,
    (left e).1.castSucc, (right e).1.castSucc)

theorem incident_mem [NeZero L] (x : LatticeSite L) {e : E} (he : e ∈ oct) :
    incident x e ∈ faces L := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_oct e).mp he⟩

theorem incident_inj (hL : 2 ≤ L) (x : LatticeSite L) :
    Set.InjOn (incident x) (oct : Set E) := by
  rintro ⟨⟨i,b⟩, j,c⟩ he ⟨⟨i',b'⟩, j',c'⟩ _ h
  have hij : i.castSucc < j.castSucc := (mem_oct _).mp he
  have hi : i = i' := Fin.ext (congrArg (fun p : FaceId L => p.2.1.val) h)
  have hj : j = j' := Fin.ext (congrArg (fun p : FaceId L => p.2.2.val) h)
  subst i' j'
  obtain ⟨rfl,rfl⟩ := base_inj hL x hij.ne (b := b) (c := c) (b' := b') (c' := c')
    (congrArg Prod.fst h)
  rfl

theorem incident_card (hL : 2 ≤ L) (x : LatticeSite L) :
    (oct.image (incident x)).card = 12 := by
  rw [Finset.card_image_of_injOn (incident_inj hL x)]
  decide

end R35.Spokes
