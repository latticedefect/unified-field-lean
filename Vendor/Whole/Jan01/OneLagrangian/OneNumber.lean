import Vendor.Whole.Jan01.OneLagrangian.Derivation
import Vendor.Whole.Jan01.CuspDressing.Event

/-!
# One number: where no light is lost, where a cell holds one unit, and where the free energy is least; and matter's law in the derivation

Tom, 2027-01-02: "please go for it", of the joins on `α` that were open.

**What the tree had**, used by name, and not joined: the derivation (`alpha_chain`), which takes it as given that the chances on the roots add up to one; matter's law (`RH.CuspDressing.matter_law`), which says what that is; the cell that holds one unit, with Maxwell's equation at its strength (`light_between`); the least place of the free energy (`RH.OneUnit.coupling_is_minimum`); and the gas of events (`RH.CuspDressing.gas_of_events`). `matter_law` and `gas_of_events` were used by no theorem.

* **`alpha_from_laws`**: the derivation with two laws of one kind. If nothing of matter is lost by the 240 roots, treated alike, whatever there is inside (`q`, `r`, `K`), then there is one number at which nothing of light is lost.
* **`one_number`**: at that number a cell holds one unit, and there the free energy `free (137 + δ)` is least, lower than at every other place above `3`. By the uniqueness in `light_between` it is the strength at which the action gives Maxwell's equation with `4πα`.
* **`events`**: the free energy with `δ` is the one without it and a gas of independent events, each of weight `δ` for a unit of the length `log β`. So that `δ` stands beside the 137 is the same as that matter's hops are independent events on that length.

**What it teaches.** Light and matter enter the derivation by the same sentence, "nothing is lost", and differ only in that light may come back.

**Triviality check.** Named theorems put end to end. No premise of `alpha_chain` is proved here; the fourth is put in another form.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.OneLagrangian

open Matrix RH.CuspDressing RH.Thesis.PackingE8
open RH.GapSurvival (spec167)
open RH.OneUnit (free)

/-- Nothing of light is lost exactly if `β` is dressed by the steps on the network. -/
theorem goesOut_iff {δ β : ℝ} (hδ : 0 < 137 + δ) (h3 : 3 < β) : goesOut δ β = 1 ↔ RH.DressedLight.Dressed (137 + δ) β := by
  rw [goesOut, light_law h3 hδ (waysOut_sum δ β)]

/-- If nothing of matter is lost by the roots, treated alike, their chances add up to one. -/
theorem kept_of_law {κ : Type*} [Fintype κ] [DecidableEq κ] {w : (Fin 8 → ℤ) → ℝ} (alike : RH.CuspDressing.Alike w) (q r : κ → ℝ) {K : Matrix κ κ ℝ} (hK : K.det ≠ 0)
    (law : ∑ v : RootWay, (cell (fun v : RootWay => w v.1) q r K).adjugate (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr v)) / K.det = 1) : ∑ v ∈ e8RootsDbl, w v = 1 := by
  have h := (matter_law alike q r hK).1 law
  rw [Finset.sum_congr rfl h, Finset.sum_const, e8RootsDbl_card, nsmul_eq_mul]; norm_num

/-- **The derivation from the two laws**: nothing of matter is lost, and nothing of light. -/
theorem alpha_from_laws {κ : Type*} [Fintype κ] [DecidableEq κ] {w : (Fin 8 → ℤ) → ℝ} (alike : RH.CuspDressing.Alike w) (q r : κ → ℝ) {K : Matrix κ κ ℝ} (hK : K.det ≠ 0)
    (law : ∑ v : RootWay, (cell (fun v : RootWay => w v.1) q r K).adjugate (Sum.inl (Sum.inl ())) (Sum.inl (Sum.inr v)) / K.det = 1)
    {v : Fin 8 → ℤ} (hv : v ∈ e8RootsDbl) {L : Fin 15} (light : spec167 L = 3) {δ : ℝ} (hδ : (δ : ℂ) = hopBesideSea L (w v)) :
    ∃ b : ℝ, (137035999149400900 / 10 ^ 15 : ℝ) < b ∧ b < 137035999149400901 / 10 ^ 15 ∧ ∀ β : ℝ, 3 < β → (goesOut δ β = 1 ↔ β = b) :=
  alpha_chain alike (kept_of_law alike q r hK law) hv light hδ

/-- **One number**: where nothing of light is lost, a cell holds one unit and the free energy is least. -/
theorem one_number {w : (Fin 8 → ℤ) → ℝ} (alike : RH.CuspDressing.Alike w) (kept : ∑ v ∈ e8RootsDbl, w v = 1) {v : Fin 8 → ℤ} (hv : v ∈ e8RootsDbl) {L : Fin 15} (light : spec167 L = 3)
    {δ : ℝ} (hδ : (δ : ℂ) = hopBesideSea L (w v)) :
    ∃ b : ℝ, (137035999149400900 / 10 ^ 15 : ℝ) < b ∧ b < 137035999149400901 / 10 ^ 15 ∧ (∀ β : ℝ, 3 < β → (goesOut δ β = 1 ↔ β = b)) ∧
      (∀ β : ℝ, CellHoldsOne δ β ↔ β = b) ∧ ∀ β : ℝ, 3 < β → β ≠ b → free (137 + δ) b < free (137 + δ) β := by
  have d : δ = (deltaRule : ℝ) := by
    have h := hδ.trans (delta_from_roots alike kept hv light)
    exact_mod_cast h
  have pos : (0 : ℝ) < 137 + δ := by
    have : (0 : ℝ) < bareRule := by rw [bare_eq]; norm_num
    rw [d]; exact this
  have big : (15 : ℝ) ≤ 137 + δ := by
    have : (15 : ℝ) ≤ bareRule := by rw [bare_eq]; norm_num
    rw [d]; exact this
  obtain ⟨b, lo, hi, h⟩ := alpha_chain alike kept hv light hδ
  have b3 : (3 : ℝ) < b := lt_trans (by norm_num) lo
  have hb : RH.DressedLight.Dressed (137 + δ) b := (goesOut_iff pos b3).1 ((h b b3).2 rfl)
  refine ⟨b, lo, hi, h, fun β => ?_, fun β h3 ne => RH.OneUnit.coupling_is_minimum big hb h3 ne⟩
  rw [cell_is_alpha]
  exact ⟨fun k => RH.DressedLight.dressed_unique k hb, fun k => k ▸ hb⟩

/-- **`δ` beside the 137 is a gas of independent events of weight `δ`.** -/
theorem events (δ β : ℝ) : HasSum (fun n : ℕ => Real.exp (-free 137 β) * ((δ * Real.log β) ^ n / n.factorial)) (Real.exp (-free (137 + δ) β)) := gas_of_events 137 δ

end RH.OneLagrangian

end

#print axioms RH.OneLagrangian.alpha_from_laws
#print axioms RH.OneLagrangian.one_number
#print axioms RH.OneLagrangian.events
