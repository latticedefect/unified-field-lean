import Vendor.Whole.Jan01.CuspDressing.Sea
import Vendor.Whole.Jan01.CuspDressing.OnE8
import Vendor.Whole.Jan01.EightReflection.Mirror
import Vendor.Whole.Dec31.ThesisCh4.RootGraph

/-!
# Why the sea's step weighs `1/240`: one price for every step, and it is the chance of one way in `E₈`

Tom, 2027-01-01: "Chase the 1/240 step".

**In plain words.** In the rule `δ = z · det'(1 − zB + 2z²)²` the number `z = 1/240` stands twice, before the determinant as the weight of the hop and inside it as the weight of a step. They are
one number, for two reasons that are apart.

* **One price.** The hop and the steps of the sea are steps of one walk, and every step of it has the same price `z`. The pencil `1 − zB + 2z²` is itself such a walk, `1 − zC`, on places with
  the place before: a step by the network, less the two ways that turn straight back (**`pencil_is_walk`**). So the hop `z` and the sea are one cofactor of one matrix `1 − z (N ⊕ C)`, with `z`
  before all of it (**`one_price`**). Light is so too: in `RH.OneLagrangian.out_or_inside` (join 902) a way out and a step inside both cost `1/β`.
* **The price is the chance of one way.** A root of `E₈` is carried to every other root by mirrors of the lattice, so a chance that treats the roots alike gives each the same
  (**`roots_alike`**), and if nothing is lost that is `1/240` (**`chance_240`**). Light needs the state with the most room for this step (`RH.OneLagrangian.ways_share`), since its 137 patterns
  are not all alike; the roots are, and need no more than the symmetry.
* **`delta_from_roots`**: so `δ` has no number put in. For every chance on the roots that treats them alike and loses nothing, the cofactor of the one walk, with that chance as the price, is `δ`.

**Numbers, not theorems** (2027-01-01). Keep the hop at `1/240` and ask each measurement for the price of the sea's step: one over `239.23(20)` (caesium 2018), `239.52(16)` (CODATA 2018), `240.12(11)`
(Harvard 2023), `240.21(16)` (CODATA 2022), `240.42(8)` (rubidium 2020). So that the step costs what the hop costs is measured, to half a part in a hundred. Other prices for the step miss, in errors of CODATA 2022:
light's `1/β` by 1,124, `1/24` by 9,455, `1/12` by 10,409, the network's own `1/3` by 400,000. This does not test the rule afresh: it was found with the size of `δ` known.

**Where matter and light part.** Light's unit counts the steps inside as well as the ways out, and so its price is `1/137.036` and not `1/137`. Here the unit has the 240 ways alone. With the steps inside counted as
light's are, the price would be one over `240.005` and `1/α = 137.0359990661`: 0.7 of its errors from caesium 2018, `−0.9` from CODATA 2018, `−6.7` from Harvard, `−5.3` from CODATA 2022, `−12.7` from rubidium. So the later
measurements are against it and the earlier are not. Why matter's unit should leave them out is not known here.

**Put in, and not derived.** That matter goes by the 240 roots, which the thesis has as an identification (chapter 10 §10.2.1). That a step of the sea and the hop are steps of one walk, which is the same
thing that is put in for light. That the unit has the ways alone. And what `Sea.lean` has: that a hop comes with one step of the whole sea.

**Another 240.** The network has the number too: `6 tr B² − 4 · 15 = 240` (`RH.AlphaNetwork.baseNet_eq`). No map from those walks to the roots is known, and it is not used here.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.CuspDressing

open Matrix RH.GapSurvival RH.Thesis.PackingE8 RH.ThesisCh4.RootGraph
open RH.EightReflection (refl)
open RH.FamilyCoupling (ip)

/-! ## 1. One price -/

section walk
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The walk on places with the place before**: go on by `B`, less the two ways that turn straight back. -/
def walkOn (B : Matrix κ κ ℂ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℂ := fromBlocks B (-(2 : ℂ) • 1) 1 0

/-- **The pencil is that walk with the price `z` for every step.** -/
theorem pencil_is_walk (B : Matrix κ κ ℂ) (z : ℂ) : (1 - z • walkOn B).det = (1 - z • B + (2 * z ^ 2) • (1 : Matrix κ κ ℂ)).det := by
  have e : (1 - z • walkOn B) = fromBlocks (1 - z • B) ((2 * z) • 1) (-z • 1) 1 := by
    rw [walkOn, fromBlocks_smul, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    congr 1
    · rw [smul_smul, zero_add, ← neg_smul]; congr 1; ring
    · rw [zero_add, neg_smul]
    · simp
  rw [e, det_fromBlocks_one₂₂]
  congr 1
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, sub_eq_add_neg (1 - z • B), ← neg_smul]
  congr 2; ring

/-- One hop, from the first place to the second. -/
def oneHop : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- **The hop and all that is closed beside it are one cofactor of one walk with one price.** -/
theorem one_price (C : Matrix κ κ ℂ) (z : ℂ) :
    (1 - z • fromBlocks oneHop 0 0 C).adjugate (Sum.inl 0) (Sum.inl 1) = z * (1 - z • C).det := by
  have e : (1 - z • fromBlocks oneHop 0 0 C) = fromBlocks (hopBlock z) 0 0 (1 - z • C) := by
    rw [fromBlocks_smul, ← fromBlocks_one, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
    congr 1
    · ext i j; fin_cases i <;> fin_cases j <;> simp [oneHop, hopBlock]
    · simp
    · simp
  rw [e, one_hop_and_the_loops]

end walk

/-! ## 2. The roots are all alike -/

/-- **A weight that treats the roots alike**: the mirror of no root changes it. -/
def Alike (w : (Fin 8 → ℤ) → ℝ) : Prop := ∀ r ∈ e8RootsDbl, ∀ x ∈ e8RootsDbl, w (refl r x) = w x

section alike
variable {w : (Fin 8 → ℤ) → ℝ} (h : Alike w)
include h

theorem alike_neg {x : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) : w (-x) = w x := by
  have e : refl x x = -x := by
    have n : ip x x = 8 := by rw [← (mem_R.1 hx).2]; simp [ip, sq]
    funext i; simp only [RH.EightReflection.refl, n, Pi.neg_apply]; norm_num; ring
  rw [← e]; exact h x hx x hx

/-- Two roots at the angle of a triangle: the mirror of their difference changes the one into the other. -/
theorem alike_near {x y : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) (hy : y ∈ e8RootsDbl) (d : dd x y = 4) : w y = w x := by
  obtain ⟨⟨xp, xs⟩, xn⟩ := mem_R.1 hx
  obtain ⟨⟨yp, ys⟩, yn⟩ := mem_R.1 hy
  have hr : x - y ∈ e8RootsDbl := by
    refine mem_R.2 ⟨⟨fun i => ?_, ?_⟩, ?_⟩
    · have a := xp i; have b := yp i
      simp only [Pi.sub_apply]; omega
    · simp only [Pi.sub_apply, Finset.sum_sub_distrib]; omega
    · have := (dot_bound xn yn).1
      simp only [Pi.sub_apply]; rw [← this, d]; norm_num
  have n : ip x (x - y) = 4 := by
    have a : ip x (x - y) = ∑ i, x i ^ 2 - dd x y := by
      simp only [ip, dd, Pi.sub_apply, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [a, xn, d]; norm_num
  have e : refl (x - y) x = y := by funext i; simp [RH.EightReflection.refl, n]
  have := h (x - y) hr x hx
  rwa [e] at this

/-- Two roots that are not at a right angle have the same weight. -/
theorem alike_linked {x y : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) (hy : y ∈ e8RootsDbl) (d : dd x y ≠ 0) : w y = w x := by
  obtain ⟨v, v8, vm⟩ := dot_values hx hy
  rcases v with v | v | v | v | v
  · rw [v8.1 v]
  · exact alike_near h hx hy v
  · exact absurd v d
  · rw [← alike_neg h hy]
    exact alike_near h hx (neg_mem hy) (by rw [dd_neg, v]; norm_num)
  · rw [vm.1 v]; exact alike_neg h hx

end alike

/-- Every root at a right angle to the first is not so to one of its neighbours. -/
theorem through_one : ∀ y ∈ e8RootsDbl, ∃ k : Fin 8, k ≠ 0 ∧ dd (two 0 1 true) (two 0 k true) ≠ 0 ∧ dd (two 0 k true) y ≠ 0 := by decide +kernel

/-- **All roots of `E₈` have the same weight**, if the weight treats them alike. -/
theorem roots_alike {w : (Fin 8 → ℤ) → ℝ} (h : Alike w) {x y : Fin 8 → ℤ} (hx : x ∈ e8RootsDbl) (hy : y ∈ e8RootsDbl) : w x = w y := by
  have a : ∀ y ∈ e8RootsDbl, w y = w (two 0 1 true) := fun y hy => by
    obtain ⟨k, hk, h1, h2⟩ := through_one y hy
    have hz := two_mem 0 k (Ne.symm hk) true
    rw [alike_linked h hz hy h2, alike_linked h (two_mem 0 1 (by decide) true) hz h1]
  rw [a x hx, a y hy]

/-- **The chance of one way is `1/240`**: the roots are treated alike and nothing is lost. -/
theorem chance_240 {w : (Fin 8 → ℤ) → ℝ} (h : Alike w) (one : ∑ v ∈ e8RootsDbl, w v = 1) {v : Fin 8 → ℤ} (hv : v ∈ e8RootsDbl) : w v = 1 / 240 := by
  rw [Finset.sum_congr rfl fun x hx => roots_alike h hx hv, Finset.sum_const, e8RootsDbl_card, nsmul_eq_mul] at one
  push_cast at one; linarith

/-- There is such a chance. -/
theorem chance_exists : ∃ w : (Fin 8 → ℤ) → ℝ, Alike w ∧ ∑ v ∈ e8RootsDbl, w v = 1 :=
  ⟨fun _ => 1 / 240, fun _ _ _ _ => rfl, by rw [Finset.sum_const, e8RootsDbl_card, nsmul_eq_mul]; norm_num⟩

/-! ## 3. The rule with no number put in -/

/-- The steps of matter's sea on the network at 167: wave by wave, each with two spins, light left out. -/
def matterWalk (L : Fin 15) : Matrix (Matter L ⊕ Matter L) (Matter L ⊕ Matter L) ℂ := walkOn (diagonal fun p => (spec167 p.1 : ℂ))

theorem matterWalk_det (L : Fin 15) (z : ℝ) : (1 - (z : ℂ) • matterWalk L).det = (matterStep L z).det := by
  rw [matterWalk, pencil_is_walk]
  congr 1
  ext i j
  by_cases h : i = j
  · subst h; simp [matterStep]
  · simp [matterStep, h]

/-- **`δ` from the roots.** One walk: a hop, and the steps of matter's sea. Its price is the chance of one way in `E₈`, for any chance that treats the roots alike and loses nothing. Its cofactor from before the
hop to after it is the rule for `δ`. -/
theorem delta_from_roots {w : (Fin 8 → ℤ) → ℝ} (h : Alike w) (one : ∑ v ∈ e8RootsDbl, w v = 1) {v : Fin 8 → ℤ} (hv : v ∈ e8RootsDbl) {L : Fin 15} (hL : spec167 L = 3) :
    (1 - (w v : ℂ) • fromBlocks oneHop 0 0 (matterWalk L)).adjugate (Sum.inl 0) (Sum.inl 1) = ((deltaRule : ℚ) : ℂ) := by
  have c : w v = (((1 / 240 : ℚ)) : ℝ) := by rw [chance_240 h one hv]; norm_num
  rw [one_price, matterWalk_det, c, sea_det hL (by norm_num), deltaRule]
  push_cast; ring

end RH.CuspDressing

end

#print axioms RH.CuspDressing.pencil_is_walk
#print axioms RH.CuspDressing.one_price
#print axioms RH.CuspDressing.roots_alike
#print axioms RH.CuspDressing.chance_240
#print axioms RH.CuspDressing.chance_exists
#print axioms RH.CuspDressing.delta_from_roots
