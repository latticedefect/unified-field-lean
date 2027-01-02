import Vendor.Whole.Jan01.OneLagrangian.Between
import Vendor.Whole.Jan01.CuspDressing.Returns

/-!
# The derivation of `1/α = 137.0359991494…` as one theorem, from its premises to the number

Tom, 2027-01-01: "we need to look up the derivation of alpha and tighten it up everywhere".

**What the tree had**, used by name, and not joined: the 137 patterns that light can carry (`light_137`), the law of light (`RH.CuspDressing.light_law`), the price of a root and `δ` from it (`chance_240`, `delta_from_roots`), and the number (`cusp_coupling`). `light_between` starts from `δ` as a formula. Here `δ` starts as what it is said to be, and the equation as what light does.

**`alpha_chain`.** Take any chance on the 240 roots of `E₈` that treats them alike and loses nothing. Let `δ` be the weight of one hop of matter at that price beside one step of its full sea at the same price (`hopBesideSea`). Let light at a place go out by each of the patterns it can carry with the weight `1/β`, and by matter's hop with `δ/β`, or go inside on the network at 167, `1/β` for each step, and come back (`goesOut`). Then there is one number `b`, `137.035999149400900 < b < 137.035999149400901`, such that for every `β > 3` nothing is lost exactly if `β = b`.

**The premises.** They are the definitions `hopBesideSea` and `goesOut`, and that `b` is nature's `1/α`. In words:

1. a site has the network at 167 inside, and light pays for a step in it what it pays for a way out (`Hop.lean`);
2. matter goes by the roots of `E₈`, while its sea is that of the operator on the 24 ways of `D₄` (`CuspDressing/Sea.lean`, `OnE8.lean`);
3. a hop of matter comes with one step of the whole sea, and the two are steps of one walk; the factor `−1/t` that the operator has before the step of each wave does not count (`Sea.lean`, `Price.lean`);
4. `δ` stands beside the 137, as one more way out (`CuspDressing/Event.lean`).

From them the 137, the determinant, its square, the missing light, the `1/240` and the number follow, and are proved.

**How `δ` was found.** By a search among 240 rules of one shape with the needed size of `δ` known; the reasons came after (`CuspDressing/CuspDressing.lean`). So that the number lies between the values of 2018 and 2022 is not a test of the premises. A new measurement is.

**Triviality check.** The theorem is the four named theorems put end to end. What it adds is that all that is assumed stands in its statement.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.OneLagrangian

open Matrix RH.CuspDressing RH.Thesis.PackingE8 RH.TwelveRound RH.DrumWalls
open RH.GapSurvival (spec167)

/-- How many patterns of a cell the light of the action can carry. -/
def carriedCount : ℕ := Module.finrank ℝ ((Ct × Ct → ℝ) ⧸ dark ℝ)

theorem carriedCount_eq : carriedCount = 137 := light_137 ℝ

/-- **One hop of matter beside one step of its full sea**, every step at the price `p`: the cofactor of the one walk, from before the hop to after it. `L` is light, which is not in the sea. -/
def hopBesideSea (L : Fin 15) (p : ℝ) : ℂ := (1 - (p : ℂ) • fromBlocks oneHop 0 0 (matterWalk L)).adjugate (Sum.inl 0) (Sum.inl 1)

/-- The ways out of a place for light: each pattern it can carry, and matter's hop. -/
def waysOut (δ β : ℝ) : Fin carriedCount ⊕ Unit → ℝ := Sum.elim (fun _ => 1 / β) fun _ => δ / β

theorem waysOut_sum (δ β : ℝ) : ∑ v, waysOut δ β v = (137 + δ) / β := by
  rw [Fintype.sum_sum_type]
  simp only [waysOut, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, carriedCount_eq, nsmul_eq_mul, Fintype.card_unit]
  push_cast; ring

/-- **What goes out in all**, of light at a place that goes out by its ways or walks on the network at 167 and comes back, `1/β` for each step. -/
def goesOut (δ β : ℝ) : ℝ :=
  ∑ v, (cell (waysOut δ β) (fun _ => 1 / β) (fun i => spec167 i / β) (lightInside β))⁻¹ (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr v))

/-- **The derivation, premises to number.** -/
theorem alpha_chain {w : (Fin 8 → ℤ) → ℝ} (alike : RH.CuspDressing.Alike w) (kept : ∑ v ∈ e8RootsDbl, w v = 1) {v : Fin 8 → ℤ} (hv : v ∈ e8RootsDbl) {L : Fin 15} (light : spec167 L = 3)
    {δ : ℝ} (hδ : (δ : ℂ) = hopBesideSea L (w v)) :
    ∃ b : ℝ, (137035999149400900 / 10 ^ 15 : ℝ) < b ∧ b < 137035999149400901 / 10 ^ 15 ∧ ∀ β : ℝ, 3 < β → (goesOut δ β = 1 ↔ β = b) := by
  have d : δ = (deltaRule : ℝ) := by
    have h := hδ.trans (delta_from_roots alike kept hv light)
    exact_mod_cast h
  obtain ⟨b, ⟨hb, lo, hi⟩, -⟩ := cusp_coupling
  have pos : (0 : ℝ) < bareRule := by rw [bare_eq]; norm_num
  refine ⟨b, lo, hi, fun β h3 => ?_⟩
  have s : ∑ u, waysOut δ β u = bareRule / β := by rw [waysOut_sum, d, bareRule]
  rw [goesOut, light_law h3 pos s]
  exact ⟨fun h => RH.DressedLight.dressed_unique h hb, fun h => h ▸ hb⟩

/-- **The premises can be met**: there is such a chance, light is one of the fifteen waves, and the weight of the hop is a real number. -/
theorem chain_starts : ∃ (w : (Fin 8 → ℤ) → ℝ) (v : Fin 8 → ℤ) (L : Fin 15) (δ : ℝ), RH.CuspDressing.Alike w ∧ ∑ v ∈ e8RootsDbl, w v = 1 ∧ v ∈ e8RootsDbl ∧ spec167 L = 3 ∧ (δ : ℂ) = hopBesideSea L (w v) := by
  obtain ⟨w, alike, kept⟩ := chance_exists
  obtain ⟨L, light⟩ := light_is_there
  have hv := two_mem 0 1 (by decide) true
  refine ⟨w, _, L, (deltaRule : ℝ), alike, kept, hv, light, ?_⟩
  rw [hopBesideSea, delta_from_roots alike kept hv light]; push_cast; rfl

end RH.OneLagrangian

end

#print axioms RH.OneLagrangian.alpha_chain
#print axioms RH.OneLagrangian.chain_starts
