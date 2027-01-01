import Mathlib
import Vendor.Whole.Dec31.ThesisCh4.RootGraph
import Vendor.Whole.Dec31.ThesisCh8.E8Moments
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 4 (September text), §4.2: 27 common neighbours, from the fourth moment

Item 51 of the chapter 4 list ("each root has 56 neighbours and each adjacent pair 27 common neighbours, so
`60480 = 240·56·27/6` plaquettes"). The 56 is `RootGraph.neighbours_card` (second moment). The 27 here is structural too:
no pair or triple enumeration.

* **The fourth moment in every direction** (`fourth_moment_dbl`): `Σ_β (u·β)⁴ = 576|u|⁴` in doubled coordinates, for every
  integer `u` — the tree's `RH.ThesisCh8.Sept.design_moments` (`Σ(x·u)⁴ = 36|u|⁴`, the 7-design
  `RH.PackingJoins.e8_isDesign_seven`), moved to doubled coordinates. The tree has two copies of the doubled roots
  (`RH.GluedGenus.e8RootsDbl`, `RH.Thesis.PackingE8.e8RootsDbl`); they are the same set by definition (`roots_same`).
* **Polarised** (`mixed_fourth`): `(a + b)⁴ + (a − b)⁴ = 2a⁴ + 12a²b² + 2b⁴` gives
  `Σ_β (α·β)²(γ·β)² = 48(|α + γ|⁴ + |α − γ|⁴ − 2|α|⁴ − 2|γ|⁴)`; for adjacent roots (`|α ± γ|² = 24, 8`) this is `18432`
  (true units `72 = 12(|α|²|γ|² + 2(α·γ)²)`).
* **The count** (`common_neighbours`): with `x = α·β`, `y = γ·β`, the terms `β = ±α, ±γ` give `4·1024` of the fourth mixed
  moment and `128` of `Σ xy = 240(α·γ) = 960` (second moment); every other root meeting both has `x, y = ±4`. So the roots
  meeting both number `(18432 − 4096)/256 = 56`, and the signed count is `(960 − 128)/16 = 52`; with `N₊₊ = N₋₋`,
  `N₊₋ = N₋₊` (negation): `N₊₊ + N₊₋ = 28`, `N₊₊ − N₊₋ = 26`, **`N₊₊ = 27`**.

**What it teaches.** The root graph is strongly regular with parameters `(240, 56, 27, 8)` only because the roots are a
4-design: the second moment fixes `k = 56`, the fourth fixes `λ = 27`. The plaquette count `240·56·27/6 = 60480` is then the
number of triangles, from two moments.
-/

set_option autoImplicit false

namespace RH.ThesisCh4.RootGraph

open Finset Matrix RH.Thesis.PackingE8

theorem roots_same : RH.GluedGenus.e8RootsDbl = e8RootsDbl := rfl

theorem dd_comm (x y : Fin 8 → ℤ) : dd x y = dd y x := by
  simp only [dd]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The fourth moment in every direction**, doubled: `Σ_β (u·β)⁴ = 576 |u|⁴`. -/
theorem fourth_moment_dbl (u : Fin 8 → ℤ) : ∑ β ∈ e8RootsDbl, dd u β ^ 4 = 576 * (∑ i, u i ^ 2) ^ 2 := by
  have h := (RH.ThesisCh8.Sept.design_moments (RH.GluedGenus.halve u)).2.1
  rw [RH.GluedGenus.e8Roots, Finset.sum_image (fun a _ b _ hab => RH.GluedGenus.halve_injective_vendored hab)] at h
  simp only [RH.GluedGenus.halve_dot_vendored] at h
  rw [roots_same] at h
  have e : ∀ x : Fin 8 → ℤ, (((∑ i, x i * u i : ℤ) : ℚ) / 4) ^ 4 = ((dd u x : ℤ) : ℚ) ^ 4 / 256 := fun x => by
    rw [dd_comm]; simp only [dd]; ring
  simp only [e, ← Finset.sum_div] at h
  have hsq : (∑ i, u i * u i) = ∑ i, u i ^ 2 := by simp [sq]
  rw [hsq] at h
  have h' : ((∑ β ∈ e8RootsDbl, dd u β ^ 4 : ℤ) : ℚ) = ((576 * (∑ i, u i ^ 2) ^ 2 : ℤ) : ℚ) := by
    push_cast at h ⊢
    linarith
  exact_mod_cast h'

theorem norm_sq_add (x y : Fin 8 → ℤ) : ∑ i, (x + y) i ^ 2 = ∑ i, x i ^ 2 + 2 * dd x y + ∑ i, y i ^ 2 := by
  simp only [Pi.add_apply, dd, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem norm_sq_sub (x y : Fin 8 → ℤ) : ∑ i, (x - y) i ^ 2 = ∑ i, x i ^ 2 - 2 * dd x y + ∑ i, y i ^ 2 := by
  simp only [Pi.sub_apply, dd, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem dd_add (u v β : Fin 8 → ℤ) : dd (u + v) β = dd u β + dd v β := by
  simp only [dd, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dd_sub (u v β : Fin 8 → ℤ) : dd (u - v) β = dd u β - dd v β := by
  simp only [dd, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- **The mixed fourth moment of two adjacent roots**: `Σ_β (α·β)²(γ·β)² = 18432` (doubled; `72` in true units). -/
theorem mixed_fourth {α γ : Fin 8 → ℤ} (hα : α ∈ e8RootsDbl) (hγ : γ ∈ e8RootsDbl) (h : dd α γ = 4) :
    ∑ β ∈ e8RootsDbl, dd α β ^ 2 * dd γ β ^ 2 = 18432 := by
  have na := (mem_R.mp hα).2; have ng := (mem_R.mp hγ).2
  have hp := fourth_moment_dbl (α + γ)
  have hm := fourth_moment_dbl (α - γ)
  have ha := fourth_moment_dbl α
  have hg := fourth_moment_dbl γ
  rw [norm_sq_add, na, ng, h] at hp
  rw [norm_sq_sub, na, ng, h] at hm
  rw [na] at ha; rw [ng] at hg
  simp only [dd_add, dd_sub] at hp hm
  have key : ∀ β, (dd α β + dd γ β) ^ 4 + (dd α β - dd γ β) ^ 4 =
      2 * dd α β ^ 4 + 12 * (dd α β ^ 2 * dd γ β ^ 2) + 2 * dd γ β ^ 4 := fun β => by ring
  have hs : ∑ β ∈ e8RootsDbl, ((dd α β + dd γ β) ^ 4 + (dd α β - dd γ β) ^ 4) =
      2 * ∑ β ∈ e8RootsDbl, dd α β ^ 4 + 12 * ∑ β ∈ e8RootsDbl, dd α β ^ 2 * dd γ β ^ 2 +
        2 * ∑ β ∈ e8RootsDbl, dd γ β ^ 4 := by
    simp only [key, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_add_distrib, hp, hm, ha, hg] at hs
  linarith

/-- **The second moment between two roots**: `Σ_β (α·β)(γ·β) = 240 (α·γ)`. -/
theorem mixed_second {α γ : Fin 8 → ℤ} : ∑ β ∈ e8RootsDbl, dd α β * dd γ β = 240 * dd α γ := by
  have hv := frame_vec (S := e8RootsDbl) (α := α) RH.ThesisCh4.Leftovers.e8_second_moment
  calc ∑ β ∈ e8RootsDbl, dd α β * dd γ β = ∑ j, γ j * ∑ β ∈ e8RootsDbl, dd α β * β j := by
        simp only [dd, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = ∑ j, γ j * (240 * α j) := by simp_rw [hv]
    _ = 240 * dd α γ := by simp only [dd, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring

/-- The number of roots at (doubled) inner products `a` with `α` and `b` with `γ`. -/
def cnt2 (α γ : Fin 8 → ℤ) (a b : ℤ) : ℕ := (e8RootsDbl.filter fun β => dd α β = a ∧ dd γ β = b).card

theorem cnt2_neg (α γ : Fin 8 → ℤ) (a b : ℤ) : cnt2 α γ (-a) (-b) = cnt2 α γ a b := by
  unfold cnt2
  rw [Finset.card_filter, Finset.card_filter, sum_neg_invariant (fun _ h => neg_mem h)]
  simp only [dd_neg, neg_inj]

/-- **27 common neighbours**: two adjacent roots have exactly 27 common neighbours. -/
theorem common_neighbours {α γ : Fin 8 → ℤ} (hα : α ∈ e8RootsDbl) (hγ : γ ∈ e8RootsDbl) (h : dd α γ = 4) :
    cnt2 α γ 4 4 = 27 := by
  have hγα : dd γ α = 4 := by rw [dd_comm]; exact h
  -- pointwise decompositions over the roots
  have pt4 : ∀ β ∈ e8RootsDbl, dd α β ^ 2 * dd γ β ^ 2 =
      1024 * ((if dd α β = 8 then 1 else 0) + (if dd α β = -8 then 1 else 0) + (if dd γ β = 8 then 1 else 0) +
        (if dd γ β = -8 then 1 else 0)) +
      256 * ((if dd α β = 4 ∧ dd γ β = 4 then 1 else 0) + (if dd α β = -4 ∧ dd γ β = -4 then 1 else 0) +
        (if dd α β = 4 ∧ dd γ β = -4 then 1 else 0) + (if dd α β = -4 ∧ dd γ β = 4 then 1 else 0)) := by
    intro β hβ
    obtain ⟨va, ea8, eam8⟩ := dot_values hα hβ
    obtain ⟨vg, eg8, egm8⟩ := dot_values hγ hβ
    rcases va with a | a | a | a | a <;> rcases vg with g | g | g | g | g <;> simp only [a, g] <;> norm_num
    all_goals first
      | (have := ea8.mp a; subst this; rw [hγα] at g; norm_num at g)
      | (have := eam8.mp a; subst this; rw [dd_neg, hγα] at g; norm_num at g)
      | (have := eg8.mp g; subst this; rw [h] at a; norm_num at a)
      | (have := egm8.mp g; subst this; rw [dd_neg, h] at a; norm_num at a)
  have pt2 : ∀ β ∈ e8RootsDbl, dd α β * dd γ β =
      32 * ((if dd α β = 8 then 1 else 0) + (if dd α β = -8 then 1 else 0) + (if dd γ β = 8 then 1 else 0) +
        (if dd γ β = -8 then 1 else 0)) +
      16 * ((if dd α β = 4 ∧ dd γ β = 4 then 1 else 0) + (if dd α β = -4 ∧ dd γ β = -4 then 1 else 0) -
        (if dd α β = 4 ∧ dd γ β = -4 then 1 else 0) - (if dd α β = -4 ∧ dd γ β = 4 then 1 else 0)) := by
    intro β hβ
    obtain ⟨va, ea8, eam8⟩ := dot_values hα hβ
    obtain ⟨vg, eg8, egm8⟩ := dot_values hγ hβ
    rcases va with a | a | a | a | a <;> rcases vg with g | g | g | g | g <;> simp only [a, g] <;> norm_num
    all_goals first
      | (have := ea8.mp a; subst this; rw [hγα] at g; norm_num at g)
      | (have := eam8.mp a; subst this; rw [dd_neg, hγα] at g; norm_num at g)
      | (have := eg8.mp g; subst this; rw [h] at a; norm_num at a)
      | (have := egm8.mp g; subst this; rw [dd_neg, h] at a; norm_num at a)
  have c8 := cnt_8 (S := e8RootsDbl) (fun _ h => h) hα
  have cm8 := cnt_m8 (S := e8RootsDbl) (fun _ h => h) hα
  have d8 := cnt_8 (S := e8RootsDbl) (fun _ h => h) hγ
  have dm8 := cnt_m8 (S := e8RootsDbl) (fun _ h => h) hγ
  rw [if_pos hα] at c8; rw [if_pos (neg_mem hα)] at cm8; rw [if_pos hγ] at d8; rw [if_pos (neg_mem hγ)] at dm8
  unfold cnt at c8 cm8 d8 dm8
  have s4 := mixed_fourth hα hγ h
  have s2 := (mixed_second (α := α) (γ := γ)).trans (by rw [h])
  rw [Finset.sum_congr rfl pt4] at s4
  rw [Finset.sum_congr rfl pt2] at s2
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole] at s4 s2
  have n1 := cnt2_neg α γ 4 4
  have n2 := cnt2_neg α γ 4 (-4)
  unfold cnt2 at n1 n2
  simp only [neg_neg] at n1 n2
  rw [c8, cm8, d8, dm8, n1, n2] at s4 s2
  unfold cnt2
  push_cast at s4 s2
  omega

end RH.ThesisCh4.RootGraph

#print axioms RH.ThesisCh4.RootGraph.fourth_moment_dbl
#print axioms RH.ThesisCh4.RootGraph.mixed_fourth
#print axioms RH.ThesisCh4.RootGraph.common_neighbours
