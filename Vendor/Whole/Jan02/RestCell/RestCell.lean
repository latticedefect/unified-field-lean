import Vendor.Whole.Jan01.OneLagrangian.Cell
import Vendor.Whole.Dec26.JitterbugPhase.ThreeCopies
import Vendor.Whole.Dec26.JitterbugPhase.Resonance

/-!
# The cell of the equation for `α` is the jitterbug at rest

Tom, 2027-01-02: "and conection tot he jitterbug", "Write the join".

**What the tree had**, used by name, and not joined. The cell whose patterns give the 137 of the equation for `α`: a site and its twelve contacts, the vectors of `{−1, 0, 1}³` of length `√2` (`RH.DrumWalls.Ct`; `RH.OneLagrangian.light_137`). Fuller's jitterbug, the twelve points `P(t)` that fold the cuboctahedron through the icosahedron to the octahedron (`RH.Jitterbug.P`). On the Grassmannian `Gr(3, 6)`, the stage `t = 1` is the one pole of the six-gluon amplitude along the jitterbug (`RH.JitterbugPhase.resonance`), the one stage at which three copies of light count six (`copies_six`), and the one the crease of the tropical Grassmannian selects (`rest_selected`, with `t = e^{βτ}`, so `τ = 0` is `t = 1`).

* **`rest_iff`**: the twelve contacts of the cell are the twelve points of the jitterbug at `t = 1`.
* **`alpha_cell_is_rest`**: so the 137 patterns that light can carry are counted on the jitterbug at rest, and that stage is the pole of the amplitude, the one where three copies of light count six, and the one the crease selects.

**What it teaches.** The count of the equation for `α` is made at the one stage of the jitterbug that the tree's theorems on the Grassmannian pick out.

**What it is not.** It does not say why the count is to be made at rest: the 137 is counted with the cube's 48 moves, and at any other stage those are not all symmetries of the cell. And the jitterbug gives no strength: its phase on `Gr(3, 6)` is light's U(1), with an angle and no value of `α` (`RH.JitterbugPhase.ring_is_light`).

**Triviality check.** `rest_iff` compares two lists of twelve vectors. New is that the two files are about one object.
-/

set_option autoImplicit false

attribute [-instance] Classical.decEq Classical.propDecidable

namespace RH.RestCell

open RH.DrumWalls RH.TwelveRound

/-- The twelve contacts, as whole vectors. -/
def restZ : List (Fin 3 → ℤ) :=
  [![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1], ![1, 0, 1], ![-1, 0, 1], ![1, 0, -1], ![-1, 0, -1],
   ![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0]]

theorem contacts_toFinset : contacts 2 = restZ.toFinset := by decide +kernel

theorem contacts_eq (c : Fin 3 → ℤ) : c ∈ contacts 2 ↔ c ∈ restZ := by rw [contacts_toFinset, List.mem_toFinset]

theorem cast_vec (a b c : ℤ) : (fun i => ((![a, b, c] : Fin 3 → ℤ) i : ℝ)) = ![(a : ℝ), (b : ℝ), (c : ℝ)] := by
  funext i; fin_cases i <;> rfl

/-- **The twelve contacts of the cell are the twelve points of the jitterbug at rest.** -/
theorem rest_iff (v : RH.Jitterbug.V3) : v ∈ RH.Jitterbug.P 1 ↔ ∃ c : Ct, v = fun i => (c.1 i : ℝ) := by
  have h : (∃ c : Ct, v = fun i => (c.1 i : ℝ)) ↔ ∃ c ∈ restZ, v = fun i => (c i : ℝ) :=
    ⟨fun ⟨c, hc⟩ => ⟨c.1, (contacts_eq c.1).1 c.2, hc⟩, fun ⟨c, hc, e⟩ => ⟨⟨c, (contacts_eq c).2 hc⟩, e⟩⟩
  rw [h]
  simp only [RH.Jitterbug.P, restZ, List.mem_cons, List.not_mem_nil, or_false, List.exists_mem_cons_iff, exists_eq_or_imp, cast_vec]
  push_cast
  rw [show (fun i => (((![-1, -1, 0] : Fin 3 → ℤ)) i : ℝ)) = ![-1, -1, 0] by funext i; fin_cases i <;> simp]
  simp only [true_and]

/-- **The count of the equation for `α` is made on the jitterbug at rest**, the stage that the amplitude, the copies of light and the crease all pick out. -/
theorem alpha_cell_is_rest :
    (∀ v : RH.Jitterbug.V3, v ∈ RH.Jitterbug.P 1 ↔ ∃ c : Ct, v = fun i => (c.1 i : ℝ)) ∧
      Module.finrank ℝ ((Ct × Ct → ℝ) ⧸ RH.OneLagrangian.dark ℝ) = 137 ∧
      (∀ t : ℝ, 0 ≤ t → (RH.JitterbugPhase.poles t = 0 ↔ t = 1)) ∧
      (∀ t : ℝ, RH.JitterbugPhase.copies t = 6 ↔ t = 1) ∧
      ∀ {E : ℝ}, 0 < E → E < 3 → ∀ τ, RH.RunningElectron.Answers (fun τ => max 0 (3 * τ)) E τ → Real.exp τ = 1 :=
  ⟨rest_iff, RH.OneLagrangian.light_137 ℝ, fun _ ht => RH.JitterbugPhase.resonance ht, fun t => (RH.JitterbugPhase.copies_six t).2.2.2,
    fun h0 h3 τ hτ => by rw [(RH.JitterbugPhase.rest_selected h0 h3).2 τ hτ, Real.exp_zero]⟩

end RH.RestCell

#print axioms RH.RestCell.rest_iff
#print axioms RH.RestCell.alpha_cell_is_rest
