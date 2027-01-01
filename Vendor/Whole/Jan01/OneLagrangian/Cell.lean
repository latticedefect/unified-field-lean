import Vendor.Whole.Jan01.OneLagrangian.Alpha
import Vendor.Whole.Dec29.DrumWalls.NodesBlock

/-!
# The 137: of the 144 patterns of a cell the light of the action can carry 137, and seven are dark to it

Tom, 2027-01-01: "go after the gap, prove the 137 are waves of this light".

**In plain words.** A cell is a site with its twelve contacts, which are the twelve ways of space in the action (`contacts_are_ways`). A pattern is a number for light that comes in at one contact and goes out at another, `12 × 12 = 144` of them. `Alpha.lean` had the 137 as 144 less the seven standing waves that the walls pin, and no theorem said that the count had to do with the light of the action. It has.

* **The light of a cell is among the patterns.** What the angles leave round the triangle of the site with two neighbouring contacts is a number for that pair, and it changes its sign when the two change places (`flux_mem`). All such patterns are light of the action (**`flux_all`**), and the cube's 48 moves turn the one as they turn the other (`flux_turned`). They are 24 of the 144.
* **What light can carry.** Take every rule that makes light of the cell out of a pattern and treats the contacts alike (`Carries`). A pattern of which no rule makes any light is dark. **`dark_fixed`**: that is so exactly if the 24 moves without the sign of the mirrors `z → −z` leave it alone. **`dark_seven`**: those are seven dimensions, the five patterns with no sign, one for each angle between two contacts, and two more (`dark_iff`). **`light_137`**: so light can carry `144 − 7 = 137`. Of every other pattern some rule makes angles on the ways with something left round a triangle, which is light that costs something (**`carried`**).
* **`alpha_from_light`**: so the equation for `α` says that what the light of the action can carry in a cell holds one unit.

**Why seven.** The 48 moves take one side of a triangle, with its direction, to each of the 48 once (`once`). So a rule can read a pattern at any pair and lay it on the sides, and all that it loses is what the mirror that turns a side round leaves alone. It is the rule of the books that no light goes from a state without a turn to a state without a turn: light has no wave that is the same from all sides.

**What it is not.** The 137 are not 137 separate waves of light: in a cell light has 24. They are the patterns that light can carry. And the seven are not the seven of the walls: of those light carries five (**`walls_carried`**), and only two are dark. So "pinned at the walls" is not why seven are left out, and "dark to light" is; the two counts agree, and the patterns do not. With other things in the place of light the number is another: the twelve contacts themselves leave out 36 (`RH.DrumWalls.nodes_block`), all patterns that change their sign 5, those on pairs at a right angle 36 (computed). That a count made so should come out at seven by chance is not rare, about one in five, since the small kinds have the dimensions 5, 3, 2 and 2.

**What is still put in.** The hop by the network at 167, which is inside the cell and not among its ways (`Hop.lean`), and `δ`. That they hold one unit together, and share it as they do, is in `Unit.lean`: no light is lost, and the state is the one with the most room.
-/

set_option autoImplicit false

noncomputable section

namespace RH.OneLagrangian

open Finset RH.TwelveRound RH.DrumWalls RH.ThesisDirac

attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ## 1. The light of a cell is a pattern on pairs of contacts -/

/-- Two contacts that are neighbours of each other: the third side of a triangle. -/
def near (c c' : Ct) : Prop := c'.1 - c.1 ∈ contacts 2

instance (c c' : Ct) : Decidable (near c c') := inferInstanceAs (Decidable (_ ∈ _))

variable (K : Type*) [Field K]

/-- **The light of a cell**, as it stands among the patterns: what is left round the triangles of the site with two neighbouring contacts. It changes its sign when the two change places. -/
def cellLight : Submodule K (Ct × Ct → K) where
  carrier := {F | (∀ c c', F (c', c) = -F (c, c')) ∧ ∀ c c', ¬ near c c' → F (c, c') = 0}
  add_mem' ha hb := ⟨fun c c' => by simp only [Pi.add_apply]; rw [ha.1, hb.1]; ring, fun c c' h => by simp only [Pi.add_apply]; rw [ha.2 c c' h, hb.2 c c' h, add_zero]⟩
  zero_mem' := ⟨fun _ _ => by simp, fun _ _ _ => rfl⟩
  smul_mem' k a ha := ⟨fun c c' => by simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.1]; ring, fun c c' h => by simp only [Pi.smul_apply, smul_eq_mul]; rw [ha.2 c c' h, mul_zero]⟩

/-- A contact as a way of the action, with no step in time. -/
def up (c : Ct) : Way := ![0, c.1 0, c.1 1, c.1 2]

theorem up_ne : ∀ c : Ct, up c ≠ 0 := by decide +kernel
theorem up_inj : ∀ c c' : Ct, up c = up c' → c = c' := by decide +kernel
theorem near_comm : ∀ c c' : Ct, near c c' → near c' c := by decide +kernel

/-- **What the light of the action leaves round the triangles at the site `x`.** -/
def fluxAt {S : Type*} [AddCommGroup S] (d : Way →+ S) (θ : S → Way → ℝ) (x : S) : Ct × Ct → ℝ := fun q => if near q.1 q.2 then round d θ x (up q.1) (up q.2) else 0

theorem flux_mem {S : Type*} [AddCommGroup S] {d : Way →+ S} {θ : S → Way → ℝ} (hθ : Back d θ) (x : S) : fluxAt d θ x ∈ cellLight ℝ := by
  refine ⟨fun c c' => ?_, fun c c' h => if_neg h⟩
  by_cases h : near c c'
  · simp only [fluxAt, if_pos h, if_pos (near_comm c c' h)]; exact round_swap d hθ x _ _
  · simp only [fluxAt, if_neg h, if_neg fun k => h (near_comm c' c k), neg_zero]

/-- **And every such pattern is light of the action**: there are angles on the ways that leave it round the triangles. -/
theorem flux_all {F : Ct × Ct → ℝ} (hF : F ∈ cellLight ℝ) : ∃ θ : Way → Way → ℝ, Back (AddMonoidHom.id Way) θ ∧ fluxAt (AddMonoidHom.id Way) θ 0 = F := by
  let θ : Way → Way → ℝ := fun y v => ∑ c : Ct, ∑ c' : Ct, if up c = y ∧ up c' = y + v then F (c, c') else 0
  have zero : ∀ v, θ 0 v = 0 := fun v => Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun c' _ => if_neg fun h => up_ne c h.1
  have side : ∀ a b : Ct, θ (up a) (up b - up a) = F (a, b) := fun a b => by
    show ∑ c : Ct, ∑ c' : Ct, (if up c = up a ∧ up c' = up a + (up b - up a) then F (c, c') else 0) = _
    rw [add_sub_cancel, Finset.sum_eq_single a (fun c _ h => Finset.sum_eq_zero fun c' _ => if_neg fun k => h (up_inj _ _ k.1)) fun h => absurd (Finset.mem_univ _) h,
      Finset.sum_eq_single b (fun c' _ h => if_neg fun k => h (up_inj _ _ k.2)) fun h => absurd (Finset.mem_univ _) h, if_pos ⟨rfl, rfl⟩]
  refine ⟨θ, fun y v => ?_, ?_⟩
  · show ∑ c : Ct, ∑ c' : Ct, (if up c = y + v ∧ up c' = y + v + -v then F (c, c') else 0) = -∑ c : Ct, ∑ c' : Ct, if up c = y ∧ up c' = y + v then F (c, c') else 0
    rw [add_neg_cancel_right, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c' _ => ?_
    by_cases h : up c = y ∧ up c' = y + v
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩, hF.1]
    · rw [if_neg h, if_neg fun k => h ⟨k.2, k.1⟩, neg_zero]
  · funext ⟨a, b⟩
    by_cases h : near a b
    · simp only [fluxAt, if_pos h, round, AddMonoidHom.id_apply]
      rw [zero, zero, zero_add, zero_add, side, sub_zero]
    · simp only [fluxAt, if_neg h]; exact (hF.2 a b h).symm

/-- A move of the cube on the ways of the action: it leaves the time alone. -/
def turnWay (g : Move) (v : Way) : Way := ![v 0, move g ![v 1, v 2, v 3] 0, move g ![v 1, v 2, v 3] 1, move g ![v 1, v 2, v 3] 2]

theorem turnWay_add (g : Move) (u v : Way) : turnWay g (u + v) = turnWay g u + turnWay g v := by
  have e : ∀ i : Fin 3, (![u 1 + v 1, u 2 + v 2, u 3 + v 3] : Fin 3 → ℤ) i = (![u 1, u 2, u 3] : Fin 3 → ℤ) i + (![v 1, v 2, v 3] : Fin 3 → ℤ) i := fun i => by fin_cases i <;> rfl
  funext i; fin_cases i
  · rfl
  · show (g.2 0 : ℤ) * (![u 1 + v 1, u 2 + v 2, u 3 + v 3] : Fin 3 → ℤ) (g.1 0) = (g.2 0 : ℤ) * (![u 1, u 2, u 3] : Fin 3 → ℤ) (g.1 0) + (g.2 0 : ℤ) * (![v 1, v 2, v 3] : Fin 3 → ℤ) (g.1 0)
    rw [e, mul_add]
  · show (g.2 1 : ℤ) * (![u 1 + v 1, u 2 + v 2, u 3 + v 3] : Fin 3 → ℤ) (g.1 1) = (g.2 1 : ℤ) * (![u 1, u 2, u 3] : Fin 3 → ℤ) (g.1 1) + (g.2 1 : ℤ) * (![v 1, v 2, v 3] : Fin 3 → ℤ) (g.1 1)
    rw [e, mul_add]
  · show (g.2 2 : ℤ) * (![u 1 + v 1, u 2 + v 2, u 3 + v 3] : Fin 3 → ℤ) (g.1 2) = (g.2 2 : ℤ) * (![u 1, u 2, u 3] : Fin 3 → ℤ) (g.1 2) + (g.2 2 : ℤ) * (![v 1, v 2, v 3] : Fin 3 → ℤ) (g.1 2)
    rw [e, mul_add]

theorem turnWay_up : ∀ (g : Move) (c : Ct), turnWay g (up c) = up (act g c) := by decide +kernel

theorem near_act : ∀ (g : Move) (c c' : Ct), near (act g c) (act g c') ↔ near c c' := by decide +kernel

/-- **A move turns the light of the action just as it turns the patterns.** -/
theorem flux_turned (g : Move) (θ : Way → Way → ℝ) : fluxAt (AddMonoidHom.id Way) (fun y v => θ (turnWay g y) (turnWay g v)) 0 = R ℝ g (fluxAt (AddMonoidHom.id Way) θ 0) := by
  have z : turnWay g 0 = 0 := by have := turnWay_add g 0 0; rw [add_zero] at this; exact left_eq_add.1 this
  have s : ∀ u v, turnWay g (u - v) = turnWay g u - turnWay g v := fun u v => by rw [eq_sub_iff_add_eq, ← turnWay_add, sub_add_cancel]
  funext q
  rw [R_apply]
  simp only [fluxAt, near_act, round, AddMonoidHom.id_apply, zero_add, z, s, turnWay_up]

/-! ## 2. What light can carry -/

/-- **A rule that makes light of a pattern**: linear, treating the contacts alike up to the cube's 48 moves, and with light of the cell for its answer. -/
def Carries (ℓ : (Ct × Ct → K) →ₗ[K] (Ct × Ct → K)) : Prop := (∀ g F, ℓ (R K g F) = R K g (ℓ F)) ∧ ∀ F, ℓ F ∈ cellLight K

/-- **The dark patterns**: no rule makes any light of them. -/
def dark : Submodule K (Ct × Ct → K) := ⨅ ℓ : {ℓ // Carries K ℓ}, LinearMap.ker ℓ.1

theorem mem_dark {F : Ct × Ct → K} : F ∈ dark K ↔ ∀ ℓ, Carries K ℓ → ℓ F = 0 := by
  simp only [dark, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]

/-- A neighbour of `c₀`. -/
def c₁ : Ct := ⟨![1, 0, 1], by decide⟩

/-- The mirror that exchanges the two. -/
def mir : Move := (Equiv.swap 1 2, fun _ => 1)

theorem mir_swaps : act mir c₀ = c₁ ∧ act mir c₁ = c₀ := by decide +kernel
theorem near₀ : near c₀ c₁ := by decide +kernel

theorem act_inj : ∀ (g : Move) (c c' : Ct), act g c = act g c' → c = c' := by decide +kernel
theorem act_back : ∀ (g : Move) (c : Ct), act g (act (inv g) c) = c := by decide +kernel

theorem inv_mul_mul (h k : Move) : mul (inv h) (mul h k) = k := by
  refine Prod.ext (Equiv.ext fun i => by simp [mul, inv]) (funext fun i => ?_)
  simp [mul, inv, ← mul_assoc, Int.units_mul_self]

theorem mul_inv_mul' (h k : Move) : mul h (mul (inv h) k) = k := by
  refine Prod.ext (Equiv.ext fun i => by simp [mul, inv]) (funext fun i => ?_)
  simp [mul, inv, ← mul_assoc, Int.units_mul_self]

theorem side_fixed : ∀ g : Move, act g c₀ = c₀ ∧ act g c₁ = c₁ → g = one := by decide +kernel
theorem act_forth : ∀ (g : Move) (c : Ct), act (inv g) (act g c) = c := by decide +kernel

theorem mul_one' (h : Move) : mul h one = h := Prod.ext (Equiv.ext fun i => by simp [mul, one]) (funext fun i => by simp [mul, one])

/-- **The 48 moves take one side of a triangle, with its direction, to each of the 48 once.** -/
theorem once (g h : Move) (h0 : act g c₀ = act h c₀) (h1 : act g c₁ = act h c₁) : g = h := by
  have e := side_fixed (mul (inv h) g) ⟨by rw [act_mul, h0, act_forth], by rw [act_mul, h1, act_forth]⟩
  rw [← mul_inv_mul' h g, e, mul_one']

/-- Every move followed by `h`. -/
def left (h : Move) : Move ≃ Move := ⟨mul h, mul (inv h), inv_mul_mul h, mul_inv_mul' h⟩

/-- **The rule that reads a pattern at the pair `p`** and lays it on the sides of the triangles, against its mirror image. -/
def make (p : Ct × Ct) : (Ct × Ct → K) →ₗ[K] (Ct × Ct → K) where
  toFun F q := ∑ g : Move, ((if (act g c₀, act g c₁) = q then F (act g p.1, act g p.2) else 0) - if (act g c₁, act g c₀) = q then F (act g p.1, act g p.2) else 0)
  map_add' F G := by
    funext q; simp only [Pi.add_apply]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> ring
  map_smul' k F := by
    funext q; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    split_ifs <;> ring

theorem make_apply (p : Ct × Ct) (F : Ct × Ct → K) (q : Ct × Ct) :
    make K p F q = ∑ g : Move, ((if (act g c₀, act g c₁) = q then F (act g p.1, act g p.2) else 0) - if (act g c₁, act g c₀) = q then F (act g p.1, act g p.2) else 0) := rfl

theorem make_carries (p : Ct × Ct) : Carries K (make K p) := by
  refine ⟨fun h F => ?_, fun F => ⟨fun c c' => ?_, fun c c' hn => ?_⟩⟩
  · funext q
    rw [R_apply, make_apply, make_apply]
    conv_rhs => rw [← Equiv.sum_comp (left h)]
    refine Finset.sum_congr rfl fun g _ => ?_
    have e : ∀ a b : Ct, ((act (left h g) a, act (left h g) b) = (act h q.1, act h q.2)) ↔ ((act g a, act g b) = q) := fun a b => by
      show ((act (mul h g) a, act (mul h g) b) = (act h q.1, act h q.2)) ↔ _
      rw [act_mul, act_mul, Prod.ext_iff, Prod.ext_iff]
      exact ⟨fun k => ⟨act_inj h _ _ k.1, act_inj h _ _ k.2⟩, fun k => ⟨congrArg (act h) k.1, congrArg (act h) k.2⟩⟩
    have f : F (act (left h g) p.1, act (left h g) p.2) = R K h F (act g p.1, act g p.2) := by
      show F (act (mul h g) p.1, act (mul h g) p.2) = _
      rw [act_mul, act_mul]; rfl
    simp only [e, f]
  · rw [make_apply, make_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    have a : ((act g c₀, act g c₁) = (c', c)) ↔ ((act g c₁, act g c₀) = (c, c')) := by rw [Prod.ext_iff, Prod.ext_iff]; exact and_comm
    have b : ((act g c₁, act g c₀) = (c', c)) ↔ ((act g c₀, act g c₁) = (c, c')) := by rw [Prod.ext_iff, Prod.ext_iff]; exact and_comm
    simp only [a, b]; ring
  · rw [make_apply]
    refine Finset.sum_eq_zero fun g _ => ?_
    have n := (near_act g c₀ c₁).2 near₀
    rw [if_neg, if_neg, sub_zero]
    · intro h; obtain ⟨a, b⟩ := Prod.mk.inj h; exact hn (by rw [← a, ← b]; exact near_comm _ _ n)
    · intro h; obtain ⟨a, b⟩ := Prod.mk.inj h; exact hn (by rw [← a, ← b]; exact n)

theorem make_value (p : Ct × Ct) (F : Ct × Ct → K) (h : Move) :
    make K p F (act h c₀, act h c₁) = F (act h p.1, act h p.2) - F (act (mul h mir) p.1, act (mul h mir) p.2) := by
  rw [make_apply, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single h (fun g _ hg => if_neg fun k => hg (once g h (Prod.ext_iff.1 k).1 (Prod.ext_iff.1 k).2)) fun c => absurd (Finset.mem_univ _) c, if_pos rfl]
  · have m0 : act (mul h mir) c₀ = act h c₁ := by rw [act_mul, mir_swaps.1]
    have m1 : act (mul h mir) c₁ = act h c₀ := by rw [act_mul, mir_swaps.2]
    rw [Finset.sum_eq_single (mul h mir) (fun g _ hg => if_neg fun k => hg (once g _ ((Prod.ext_iff.1 k).2.trans m0.symm) ((Prod.ext_iff.1 k).1.trans m1.symm))) fun c => absurd (Finset.mem_univ _) c, if_pos (by rw [m0, m1])]

/-- The mirrors that exchange two axes, six of them. -/
def six : Fin 6 → Move := ![(Equiv.swap 0 1, ![1, 1, 1]), (Equiv.swap 0 1, ![-1, -1, 1]), (Equiv.swap 0 2, ![1, 1, 1]), (Equiv.swap 0 2, ![-1, 1, -1]), (Equiv.swap 1 2, ![1, 1, 1]), (Equiv.swap 1 2, ![1, -1, -1])]

theorem six_conj : ∀ i, ∃ h : Move, six i = mul (mul h mir) (inv h) := by decide +kernel

/-- They make the 24 moves without the sign of the mirrors `z → −z`. -/
theorem six_make : ∀ g : Move, chi 2 g = 1 → (∃ i j, g = mul (six i) (six j)) ∨ ∃ i j k, g = mul (six i) (mul (six j) (six k)) := by decide +kernel

/-- Each side of a triangle is turned round by one of them. -/
theorem side_turned : ∀ c c' : Ct, near c c' → ∃ g : Move, act g c = c' ∧ act g c' = c ∧ chi 2 g = 1 := by decide +kernel

theorem R_mul (a b : Move) (F : Ct × Ct → K) : R K (mul a b) F = R K b (R K a F) := by
  funext q; rw [R_apply, R_apply, R_apply, act_mul, act_mul]

theorem dark_six {F : Ct × Ct → K} (hF : F ∈ dark K) (i : Fin 6) : R K (six i) F = F := by
  obtain ⟨h, e⟩ := six_conj i
  funext q
  have z := congrFun ((mem_dark K).1 hF _ (make_carries K (act (inv h) q.1, act (inv h) q.2))) (act h c₀, act h c₁)
  rw [make_value, Pi.zero_apply, sub_eq_zero] at z
  have z' : F (act h (act (inv h) q.1), act h (act (inv h) q.2)) = F (act (mul h mir) (act (inv h) q.1), act (mul h mir) (act (inv h) q.2)) := z
  rw [R_apply, e, act_mul (mul h mir) (inv h), act_mul (mul h mir) (inv h), ← z', act_back, act_back]

/-- **A pattern is dark exactly if the 24 moves without the sign of the mirrors `z → −z` leave it alone.** -/
theorem dark_fixed {F : Ct × Ct → K} [CharZero K] : F ∈ dark K ↔ ∀ g, chi 2 g = 1 → R K g F = F := by
  constructor
  · intro h g hg
    rcases six_make g hg with ⟨i, j, rfl⟩ | ⟨i, j, k, rfl⟩
    · rw [R_mul, dark_six K h, dark_six K h]
    · rw [R_mul, R_mul, dark_six K h, dark_six K h, dark_six K h]
  · intro h
    refine (mem_dark K).2 fun ℓ hℓ => funext fun q => ?_
    by_cases n : near q.1 q.2
    · obtain ⟨g, g1, g2, g3⟩ := side_turned _ _ n
      have a := congrFun (hℓ.1 g F) q
      rw [h g g3, R_apply, g1, g2, (hℓ.2 F).1 q.1 q.2] at a
      have b : (2 : K) * ℓ F q = 0 := by linear_combination a
      exact (mul_eq_zero.1 b).resolve_left two_ne_zero
    · exact (hℓ.2 F).2 _ _ n

theorem sign_total : ∑ g, (1 + chi 2 g) = 48 := by decide +kernel
theorem sign_or : ∀ g, chi 2 g = 1 ∨ chi 2 g = -1 := by decide +kernel
theorem sign_centre : chi 2 centre = -1 := by decide +kernel

/-- **Which they are**: the five patterns with no sign, one for each angle between two contacts, and the two that change their sign in the mirrors `z → −z` and not in the others. -/
theorem dark_iff [CharZero K] (F : Ct × Ct → K) : F ∈ dark K ↔ F ∈ kind K (chi 0) ⊔ kind K (chi 2) := by
  obtain ⟨m0, i0, q0⟩ := signs 0 (by decide)
  obtain ⟨m2, i2, q2⟩ := signs 2 (by decide)
  rw [dark_fixed]
  constructor
  · intro h
    have e : P K (chi 0) F + P K (chi 2) F = (48 : K) • F := by
      funext p
      simp only [Pi.add_apply, P_apply, ← Finset.sum_add_distrib, Pi.smul_apply, smul_eq_mul, chi_zero]
      have hg : ∀ g, ((1 : ℤ) : K) * F (act g p.1, act g p.2) + (chi 2 g : K) * F (act g p.1, act g p.2) = ((1 + chi 2 g : ℤ) : K) * F p := fun g => by
        rcases sign_or g with h1 | h1
        · have := congrFun (h g h1) p; rw [R_apply] at this; rw [this, h1]; push_cast; ring
        · rw [h1]; push_cast; ring
      rw [Finset.sum_congr rfl fun g _ => hg g, ← Finset.sum_mul]
      have := congrArg (Int.cast : ℤ → K) sign_total; push_cast at this ⊢; rw [this]
    have hF : F = (48 : K)⁻¹ • (P K (chi 0) F + P K (chi 2) F) := by rw [e, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
    rw [hF]
    exact Submodule.smul_mem _ _ (Submodule.add_mem_sup (LinearMap.mem_range_self _ F) (LinearMap.mem_range_self _ F))
  · intro hF g hg
    obtain ⟨A, hA, B, hB, rfl⟩ := Submodule.mem_sup.1 hF
    have a := (standing_iff K (chi 0) m0 i0 q0 A).1 hA g
    have b := (standing_iff K (chi 2) m2 i2 q2 B).1 hB g
    rw [map_add, a, b, chi_zero, hg]; simp

/-- **Seven are dark**: `5 + 2`. -/
theorem dark_seven [CharZero K] : Module.finrank K (dark K) = 7 := by
  obtain ⟨m0, i0, q0⟩ := signs 0 (by decide)
  obtain ⟨m2, i2, q2⟩ := signs 2 (by decide)
  rw [show dark K = kind K (chi 0) ⊔ kind K (chi 2) from Submodule.ext (dark_iff K)]
  have hinf : kind K (chi 0) ⊓ kind K (chi 2) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun F hF => ?_
    have a := (standing_iff K (chi 0) m0 i0 q0 F).1 hF.1 centre
    have b := (standing_iff K (chi 2) m2 i2 q2 F).1 hF.2 centre
    rw [a, sign_centre, chi_zero] at b
    have e : F = -F := by push_cast at b; simpa using b
    have : (2 : K) • F = 0 := by
      rw [two_smul]; nth_rw 2 [e]; exact add_neg_cancel F
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  have h := Submodule.finrank_sup_add_finrank_inf_eq (kind K (chi 0)) (kind K (chi 2))
  rw [hinf, finrank_bot, add_zero, finrank_kinds, finrank_kinds] at h
  rw [h]; rfl

theorem mir_signs : chi 2 mir = 1 ∧ chi 1 mir = -1 ∧ chi 3 mir = -1 := by decide +kernel

/-- **They are not the seven that the walls pin.** Of those, the three that change their sign only in the mirrors `x ↔ y` and the two handed ones are carried by light: nothing of them is dark. Only the other two are. -/
theorem walls_carried [CharZero K] {k : Fin 10} (hk : k = 1 ∨ k = 3) {F : Ct × Ct → K} (hF : F ∈ kind K (chi k)) (hd : F ∈ dark K) : F = 0 := by
  have a := (dark_fixed K).1 hd mir mir_signs.1
  have b : R K mir F = -F := by
    rcases hk with rfl | rfl
    · obtain ⟨m, i, q⟩ := signs 1 (by decide)
      have := (standing_iff K (chi 1) m i q F).1 hF mir
      rw [this, mir_signs.2.1]; simp
    · obtain ⟨m, i, q⟩ := signs 3 (by decide)
      have := (standing_iff K (chi 3) m i q F).1 hF mir
      rw [this, mir_signs.2.2]; simp
  funext q
  have c := congrFun (a.symm.trans b) q
  rw [Pi.neg_apply] at c
  have : (2 : K) * F q = 0 := by linear_combination c
  exact (mul_eq_zero.1 this).resolve_left two_ne_zero

/-- **Light can carry 137**: the patterns of a cell, up to what is dark to the light of the action, have `144 − 7` dimensions. -/
theorem light_137 [CharZero K] : Module.finrank K ((Ct × Ct → K) ⧸ dark K) = 137 := by
  have h := Submodule.finrank_quotient_add_finrank (dark K)
  rw [dark_seven, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, ringing_seven.1] at h
  omega

/-- **What is not dark is carried**: there is a rule, the same at every contact, that makes of it angles on the ways of the action with something left round a triangle, and that is light that costs something. -/
theorem carried {F : Ct × Ct → ℝ} (hF : F ∉ dark ℝ) : ∃ ℓ, Carries ℝ ℓ ∧ ∃ θ : Way → Way → ℝ, Back (AddMonoidHom.id Way) θ ∧ fluxAt (AddMonoidHom.id Way) θ 0 = ℓ F ∧
    ∃ c c' : Ct, near c c' ∧ round (AddMonoidHom.id Way) θ 0 (up c) (up c') ≠ 0 := by
  have h : ∃ ℓ, Carries ℝ ℓ ∧ ℓ F ≠ 0 := by
    by_contra k; push Not at k; exact hF ((mem_dark ℝ).2 k)
  obtain ⟨ℓ, hℓ, h0⟩ := h
  obtain ⟨θ, hθ, e⟩ := flux_all (hℓ.2 F)
  refine ⟨ℓ, hℓ, θ, hθ, e, ?_⟩
  obtain ⟨q, hq⟩ := Function.ne_iff.1 h0
  have n : near q.1 q.2 := by by_contra n; exact hq ((hℓ.2 F).2 _ _ n)
  refine ⟨q.1, q.2, n, fun z => hq ?_⟩
  rw [← e]; simp only [fluxAt, if_pos n, z]; rfl

/-! ## 3. The equation for `α` -/

/-- **The open waves of a cell are what light can carry.** -/
theorem open_is_carried : openWaves = Module.finrank ℝ ((Ct × Ct → ℝ) ⧸ dark ℝ) := by rw [open_137, light_137]; rfl

/-- **The equation for `α`, with the count taken from light**: what the light of the action can carry in a cell holds one unit. -/
theorem alpha_from_light {δ β : ℝ} : CellHoldsOne δ β ↔ 3 < β ∧ ((Module.finrank ℝ ((Ct × Ct → ℝ) ⧸ dark ℝ) : ℝ) - 15 + δ) * holds β + ∑ i, holds (β - RH.GapSurvival.spec167 i) = 1 := by
  rw [CellHoldsOne, show ((openWaves : ℤ) : ℝ) = (Module.finrank ℝ ((Ct × Ct → ℝ) ⧸ dark ℝ) : ℝ) by rw [open_is_carried]; norm_cast]

end RH.OneLagrangian

#print axioms RH.OneLagrangian.flux_all
#print axioms RH.OneLagrangian.flux_turned
#print axioms RH.OneLagrangian.dark_fixed
#print axioms RH.OneLagrangian.dark_iff
#print axioms RH.OneLagrangian.dark_seven
#print axioms RH.OneLagrangian.light_137
#print axioms RH.OneLagrangian.carried
#print axioms RH.OneLagrangian.walls_carried
#print axioms RH.OneLagrangian.alpha_from_light
