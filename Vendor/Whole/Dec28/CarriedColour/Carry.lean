import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMIRBasin.ConcreteLinkIntegrate

/-!
# Turning many links at once, each by a colour that the field itself carries

Tom, 2026-12-28: "you sure we have this just in the math just look for it".

What was there: ym_gap's `CurrentMoment` (2026-11-18) and `RH.SharedLink.variance_flatTwist` bound the current of a twist whose colours are fixed in advance; Seth's `R35.Ward.ward` turns by a fixed element with a weight that may read the whole
field; `RH.SharedLink.frame_sum` lets the other links carry the colour of one link. ym_gap's `PLAN.md` (row R8) asks for the colour of every link to be carried by the field. Here is the change of variables for that.

* `Blind F l`: `F` does not read the link `l`. `stepL g l`: the link `l` multiplied on the left by `g U`. **`stepL_preserving`**: it keeps Haar measure when `g` is blind to `l`.
* `carried γ ls`: the links of the list turned one after another. **`carried_preserving`**: it keeps Haar measure.
* **`carried_apply`**: if each link's turn is blind to the links after it in the list, then every link of the list is turned by the value of its turn at the field one started from.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CarriedColour

open MeasureTheory StatementsV3 YMIRBasin.ConcreteLink

variable {N L : ℕ}

/-- `F` does not read the link `l`. -/
def Blind {Y : Type*} (F : LatticeConfig N L → Y) (l : Link L) : Prop := ∀ U v, F (linkUpdate U l.1 l.2 v) = F U

/-- The link `l` multiplied on the left by `g U`. -/
def stepL (g : LatticeConfig N L → SUN N) (l : Link L) (U : LatticeConfig N L) : LatticeConfig N L := linkUpdate U l.1 l.2 (g U * U l.1 l.2)

theorem linkUpdate_twice (U : LatticeConfig N L) (l : Link L) (v w : SUN N) : linkUpdate (linkUpdate U l.1 l.2 v) l.1 l.2 w = linkUpdate U l.1 l.2 w := by
  simp [linkUpdate]

theorem stepL_same (g : LatticeConfig N L → SUN N) (l : Link L) (U : LatticeConfig N L) : stepL g l U l.1 l.2 = g U * U l.1 l.2 := linkUpdate_same _ _ _ _

theorem stepL_of_ne (g : LatticeConfig N L → SUN N) {l m : Link L} (h : m ≠ l) (U : LatticeConfig N L) : stepL g l U m.1 m.2 = U m.1 m.2 :=
  linkUpdate_of_ne U _ h

/-- The links of the list turned one after another, the last first. -/
def carried (γ : Link L → LatticeConfig N L → SUN N) : List (Link L) → LatticeConfig N L → LatticeConfig N L
  | [], U => U
  | l :: ls, U => stepL (γ l) l (carried γ ls U)

/-- A function blind to every link of the list does not see the turns. -/
theorem carried_blind {Y : Type*} {F : LatticeConfig N L → Y} (γ : Link L → LatticeConfig N L → SUN N) :
    ∀ {ls : List (Link L)}, (∀ l ∈ ls, Blind F l) → ∀ U, F (carried γ ls U) = F U
  | [], _, _ => rfl
  | l :: ls, h, U => by
    show F (linkUpdate _ _ _ _) = _
    rw [h l (by simp)]
    exact carried_blind γ (fun m hm => h m (by simp [hm])) U

/-- **Every link of the list is turned by the value of its turn at the starting field**, if each turn is blind to the links after it. -/
theorem carried_apply (γ : Link L → LatticeConfig N L → SUN N) :
    ∀ {ls : List (Link L)}, ls.Nodup → ls.Pairwise (fun l m => Blind (γ l) m) → ∀ (U : LatticeConfig N L) (m : Link L),
      carried γ ls U m.1 m.2 = (if m ∈ ls then γ m U else 1) * U m.1 m.2
  | [], _, _, U, m => by simp [carried]
  | l :: ls, hn, hp, U, m => by
    rw [List.nodup_cons] at hn
    rw [List.pairwise_cons] at hp
    have ih := carried_apply γ hn.2 hp.2 U
    by_cases h : m = l
    · subst h
      show stepL (γ m) m (carried γ ls U) m.1 m.2 = _
      rw [stepL_same, carried_blind γ hp.1, ih m, if_neg hn.1, one_mul, if_pos (by simp)]
    · show stepL (γ l) l (carried γ ls U) m.1 m.2 = _
      rw [stepL_of_ne _ h, ih m]
      simp [h]

section measure

variable [NeZero L]

/-- Replacing one link by an independent Haar element. -/
theorem linkUpdate_preserving (l : Link L) :
    MeasurePreserving (fun p : LatticeConfig N L × SUN N => linkUpdate p.1 l.1 l.2 p.2) ((latticeHaar N L).prod (sunHaar N)) (latticeHaar N L) := by
  have h1 := (measurePreserving_uncurry N L).prod (MeasurePreserving.id (sunHaar N))
  have h2 := measurePreserving_update_pi (fun _ : Link L => sunHaar N) l
  have h3 := (measurePreserving_uncurry N L).symm
  have h := h3.comp (h2.comp h1)
  convert h using 1
  funext p
  exact linkUpdate_eq_symm p.1 l.1 l.2 p.2

/-- **One link turned by what the others say keeps Haar measure.** -/
theorem stepL_preserving {g : LatticeConfig N L → SUN N} (hg : Measurable g) {l : Link L} (hb : Blind g l) :
    MeasurePreserving (stepL g l) (latticeHaar N L) (latticeHaar N L) := by
  have hu := linkUpdate_preserving (N := N) l
  have hm : Measurable (stepL g l) := by
    have : Measurable fun U : LatticeConfig N L => (U, g U * U l.1 l.2) :=
      measurable_id.prodMk (hg.mul ((measurable_pi_apply l.2).comp (measurable_pi_apply l.1)))
    exact hu.measurable.comp this
  have hs : MeasurePreserving (fun p : LatticeConfig N L × SUN N => (p.1, g p.1 * p.2)) ((latticeHaar N L).prod (sunHaar N)) ((latticeHaar N L).prod (sunHaar N)) :=
    (MeasurePreserving.id (latticeHaar N L)).skew_product (g := fun U v => g U * v) ((hg.comp measurable_fst).mul measurable_snd)
      (Filter.Eventually.of_forall fun U => (measurePreserving_mul_left (sunHaar N) (g U)).map_eq)
  refine ⟨hm, ?_⟩
  have hf : (stepL g l) ∘ (fun p : LatticeConfig N L × SUN N => linkUpdate p.1 l.1 l.2 p.2) =
      (fun p : LatticeConfig N L × SUN N => linkUpdate p.1 l.1 l.2 p.2) ∘ fun p => (p.1, g p.1 * p.2) := by
    funext p
    show stepL g l (linkUpdate p.1 l.1 l.2 p.2) = linkUpdate p.1 l.1 l.2 (g p.1 * p.2)
    rw [stepL, linkUpdate_twice, linkUpdate_same, hb]
  calc Measure.map (stepL g l) (latticeHaar N L) =
        Measure.map (stepL g l) (Measure.map (fun p : LatticeConfig N L × SUN N => linkUpdate p.1 l.1 l.2 p.2) ((latticeHaar N L).prod (sunHaar N))) := by rw [hu.map_eq]
    _ = Measure.map ((fun p : LatticeConfig N L × SUN N => linkUpdate p.1 l.1 l.2 p.2) ∘ fun p => (p.1, g p.1 * p.2)) ((latticeHaar N L).prod (sunHaar N)) := by
        rw [Measure.map_map hm hu.measurable, hf]
    _ = latticeHaar N L := (hu.comp hs).map_eq

/-- **Turning the links by colours that the field carries keeps Haar measure.** -/
theorem carried_preserving {γ : Link L → LatticeConfig N L → SUN N} :
    ∀ {ls : List (Link L)}, (∀ l ∈ ls, Measurable (γ l) ∧ Blind (γ l) l) → MeasurePreserving (carried γ ls) (latticeHaar N L) (latticeHaar N L)
  | [], _ => MeasurePreserving.id _
  | l :: ls, h => (stepL_preserving (h l (by simp)).1 (h l (by simp)).2).comp (carried_preserving fun m hm => h m (by simp [hm]))

end measure

end RH.CarriedColour

end

#print axioms RH.CarriedColour.carried_apply
#print axioms RH.CarriedColour.carried_preserving
