import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DRMix
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DRShear

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Filter StatementsV3 R35.Spokes R35.Cut R35.Block YMIRBasin.ConcreteLink
noncomputable section
namespace R35.Twist

variable {L : ℕ}
local notation "Ω" => LatticeConfig 2 L
local notation "H" => latticeHaar 2 L

def edgeAt (z : LatticeSite L) (t i : ℕ) : Link L := (pt z t i, 1)

def runLinks (z : LatticeSite L) (t m : ℕ) : Finset (Link L) :=
  (Finset.range m).image (edgeAt z t)

theorem edge_in (z : LatticeSite L) (t : ℕ) {m i : ℕ} (hi : i < m) :
    edgeAt z t i ∈ runLinks z t m := Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩

theorem edge_inj (z : LatticeSite L) (t : ℕ) {i j : ℕ} (hi : i < L) (hj : j < L)
    (he : edgeAt z t i = edgeAt z t j) : i = j := by
  have h : pt z t i 1 = pt z t j 1 := congrArg (fun e : Link L => e.1 1) he
  simp only [pt, Pi.add_apply, Pi.single_eq_same] at h
  have h' := congrArg ZMod.val (add_left_cancel h)
  rwa [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at h'

theorem run_card (z : LatticeSite L) (t m : ℕ) (hl : m ≤ L) :
    (runLinks z t m).card = m := by
  rw [runLinks, Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj
  exact edge_inj z t (lt_of_lt_of_le (Finset.mem_range.mp hi) hl)
    (lt_of_lt_of_le (Finset.mem_range.mp hj) hl)

theorem run_in (z : LatticeSite L) (t : ℕ) {m n : ℕ} (hl : m ≤ n) :
    runLinks z t m ⊆ runLinks z t n :=
  Finset.image_mono (edgeAt z t) (Finset.range_mono hl)

theorem run_free [NeZero L] (z : LatticeSite L) (t m : ℕ) (hl : m ≤ L) :
    ∀ e ∈ runLinks z t m, ∀ f ∈ runLinks z t m, e ≠ f → ¬ coface e f :=
  fun e he f hf => strand_separated z t e (run_in z t hl he) f (run_in z t hl hf)

theorem prefix_eq (z : LatticeSite L) (t m : ℕ) (u v : Ω)
    (h : ∀ i < m, u (pt z t i) 1 = v (pt z t i) 1) :
    horizontal u z t m = horizontal v z t m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [horizontal, horizontal, ih (fun i hi => h i (by omega)), h m (by omega)]

theorem prefix_cont (z : LatticeSite L) (t m : ℕ) :
    Continuous (fun u : Ω => horizontal u z t m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih => exact ih.mul ((continuous_apply _).comp (continuous_apply _))

/-- The axis at each new link is transported by the unmodified prefix. -/
def along (z : LatticeSite L) (t i : ℕ) (g : SUN 2) : C(Ω, SUN 2) :=
  ⟨fun u => (horizontal u z t i)⁻¹ * g * horizontal u z t i,
    ((prefix_cont z t i).inv.mul continuous_const).mul (prefix_cont z t i)⟩

theorem along_away (z : LatticeSite L) (t i : ℕ) (g : SUN 2) (hl : i < L) (u v : Ω) :
    along z t i g (splice {edgeAt z t i} u v) = along z t i g u := by
  have he : horizontal (splice {edgeAt z t i} u v) z t i = horizontal u z t i := by
    apply prefix_eq
    intro j hj
    exact if_neg (fun h => hj.ne (edge_inj z t (hj.trans hl) hl (Finset.mem_singleton.mp h)))
  simp only [along, ContinuousMap.coe_mk, he]

/-- Modify the last link first, so each multiplier sees the original prefix. -/
def spread (z : LatticeSite L) (t : ℕ) (g : SUN 2) : ℕ → C(Ω, Ω)
  | 0 => ContinuousMap.id _
  | i+1 => (spread z t g i).comp
      ⟨shear (edgeAt z t i) (along z t i g), shear_cont _ _⟩

theorem spread_off (z : LatticeSite L) (t : ℕ) (g : SUN 2) (m : ℕ) (u : Ω)
    (e : Link L) (he : e ∉ runLinks z t m) :
    spread z t g m u e.1 e.2 = u e.1 e.2 := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih =>
    have hn : e ∉ runLinks z t m := fun a => he (run_in z t (Nat.le_succ m) a)
    have hne : e ≠ edgeAt z t m := fun h => he (h.symm ▸ edge_in z t (Nat.lt_succ_self m))
    change spread z t g m (shear _ _ u) e.1 e.2 = _
    rw [ih _ hn]
    exact if_neg hne

theorem spread_on (z : LatticeSite L) (t : ℕ) (g : SUN 2) (m : ℕ) (hl : m ≤ L)
    (u : Ω) (i : ℕ) (hi : i < m) :
    spread z t g m u (pt z t i) 1 = along z t i g u * u (pt z t i) 1 := by
  induction m generalizing u with
  | zero => omega
  | succ m ih =>
    let v := shear (edgeAt z t m) (along z t m g) u
    have he (j : ℕ) (hj : j < m) : v (pt z t j) 1 = u (pt z t j) 1 :=
      if_neg (fun h => hj.ne (edge_inj z t (by omega) (by omega) h))
    change spread z t g m v (pt z t i) 1 = _
    by_cases h : i = m
    · subst i
      have hn : edgeAt z t m ∉ runLinks z t m := by
        intro h
        obtain ⟨j,hj,h⟩ := Finset.mem_image.mp h
        have hj' := Finset.mem_range.mp hj
        exact hj'.ne (edge_inj z t (by omega) (by omega) h)
      exact (spread_off z t g m v _ hn).trans (if_pos rfl)
    · have hi' : i < m := by omega
      have ha : along z t i g v = along z t i g u := by
        have ht := prefix_eq z t i v u (fun j hj => he j (hj.trans hi'))
        simp only [along, ContinuousMap.coe_mk, ht]
      rw [ih (by omega) v hi', ha, he i hi']

theorem spread_product (z : LatticeSite L) (t : ℕ) (g : SUN 2) (m : ℕ) (hl : m ≤ L) (u : Ω) :
    horizontal (spread z t g m u) z t m = g^m * horizontal u z t m := by
  suffices ∀ i ≤ m, horizontal (spread z t g m u) z t i = g^i * horizontal u z t i from
    this m le_rfl
  intro i hi
  induction i with
  | zero => simp [horizontal]
  | succ i ih =>
    rw [horizontal, ih (by omega), spread_on z t g m hl u i hi, horizontal, pow_succ]
    change g^i * horizontal u z t i *
      ((horizontal u z t i)⁻¹ * g * horizontal u z t i * u (pt z t i) 1) = _
    group

theorem spread_mix (z : LatticeSite L) (t m : ℕ) (hl : m ≤ L) (u : Ω)
    {p a : ℝ} {g h : SUN 2} (hm : Mix p a g h 1) (e : Link L) (he : e ∈ runLinks z t m) :
    Mix p a (spread z t g m u e.1 e.2) (spread z t h m u e.1 e.2) (u e.1 e.2) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  have hi' := Finset.mem_range.mp hi
  change Mix p a (spread z t g m u (pt z t i) 1) (spread z t h m u (pt z t i) 1) _
  rw [spread_on z t g m hl u i hi', spread_on z t h m hl u i hi']
  have ht := ((hm.left (horizontal u z t i)⁻¹).right (horizontal u z t i)).right (u (pt z t i) 1)
  rw [mul_one, inv_mul_cancel, one_mul] at ht
  exact ht

theorem spread_refresh [NeZero L] (S : Finset (Link L)) (x : Ω) (z : LatticeSite L)
    (t m : ℕ) (hl : m ≤ L) (hs : runLinks z t m ⊆ S) (g : SUN 2) (F : C(Ω, ℝ)) :
    refresh S (F.comp (spread z t g m)) x = refresh S F x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have he := hs (edge_in z t (Nat.lt_succ_self m))
    exact (shear_refresh S x _ he _ (along_away z t m g hl)
      (F.comp (spread z t g m)) _ (fun _ => rfl)).trans
      (ih (by omega) ((run_in z t (Nat.le_succ m)).trans hs))

end R35.Twist
