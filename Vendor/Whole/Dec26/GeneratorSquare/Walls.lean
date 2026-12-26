import Vendor.Whole.Dec26.GeneratorSquare.Square
import Vendor.Whole.Dec24.GravityLaw.QuantumWalls
import Vendor.Whole.Dec24.GravityLaw.Root

/-!
# The walls of the quantised universe give the resolvent of the evolution's generator

Tom, 2026-12-26: "lets look at other parts of the lean here explore can we close an open issues", "Push, keep chasing".

`LIVE_PROOF.md` §1, "What stands between the tree and Root I with nothing left open", item 3: the quantisation link as a clause, `quantum_walls` joined into the
statement, and the same for the evolution in `s`. This file does the first half.

`RH.GravityLaw.QuantumWalls.quantum_walls` quantises the constraint of Bianchi IX: a wave equation whose space part is the Laplacian of the half-plane plus the
potential of the walls, `c s² wallPot`, which grows without bound as `s → ∞`. Its solutions with a damping `η > 0` tend, toward the singularity, to a wave `u` that is
zero beyond the walls and solves the Dirichlet problem on the tile: `(u, f − (1 + η)u)` is in the graph of the closed Laplacian. `Square.lean`: the closed Laplacian is
`energy² + ¼`, `energy` the generator of the evolution of the waves in the time `log s`.

* **`walls_resolvent`**: so `(energy² + 5/4 + η) u = f`: the walls of the quantised universe give the resolvent of the square of the generator, with nothing left of the
  potential but the Dirichlet condition.
* `walls_coeff`: on the wave `ψ_j`, the coefficient of `u` is that of `f` over `γ_j² + 5/4 + η`.
* **`quantised_table`**: one complete family of normalised waves with a self-adjoint, non-negative generator, `lapOp.closure = energy² + ¼`, and the walls' resolvent.
* **`RootI_quantised`**: the 45 clauses of `RootI`, `quantum_walls`, and `quantised_table`, as one statement.

**Triviality check.** `walls_resolvent` is `quantum_walls` read through `generator_sq`: the walls and the evolution had been proved apart, the first ending at the closed
Laplacian and the second at the generator, and the content is that they are the same operator. `RootI_quantised` is a conjunction of proved theorems.

What is not here: the second half of item 3, the evolution in `s` itself, that a solution of the whole wave equation in `s` follows the Dirichlet evolution at late times
(row B3, "not stated"). The resolvent is at the end of the walls' limit, not along it.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open MeasureTheory Set Filter RH.BilliardBound RH.GravityLaw.Evolution RH.GravityLaw.WaveBasis RH.GravityLaw.QuantumWalls RH.GravityLaw.BianchiNine
open scoped Topology

theorem mem_top {F : WaveFamily} (hF : F.space = ⊤) (v : H) : v ∈ F.space := by
  rw [hF]
  trivial

/-- **The walls give the resolvent.** As the universe nears the singularity, the solution of the quantised constraint with the real potential
of the walls tends to a wave `u` that is zero beyond the walls (`quantum_walls`), and that wave solves `(energy² + 5/4 + η) u = f`, with `energy`
the generator of the evolution of the waves. -/
theorem walls_resolvent {c η : ℝ} (hc : 0 < c) (hη : 0 < η) {F : WaveFamily} (hF : F.space = ⊤) (hn : ∀ j, ‖F.vec j‖ = 1) {f : L2}
    (hf : RelOdd f) :
    ∃ u : L2, Tendsto (fun s => wave (qs c η s) f) atTop (𝓝 u) ∧ (∀ᵐ z, z ∉ bigTable → u z = 0) ∧
      ∃ (h1 : (⟨res u, mem_top hF _⟩ : F.space) ∈ F.energy.domain) (h2 : F.energy ⟨_, h1⟩ ∈ F.energy.domain),
        F.energy ⟨_, h2⟩ + ((5 / 4 + η : ℝ) : ℂ) • (⟨res u, mem_top hF _⟩ : F.space) = ⟨res f, mem_top hF _⟩ := by
  obtain ⟨-, -, h⟩ := quantum_walls hc hη
  obtain ⟨-, u, hu, hz, hg⟩ := h f hf
  refine ⟨u, hu, hz, ?_⟩
  obtain ⟨h1, h2, e⟩ := (generator_sq hF hn ⟨res u, mem_top hF _⟩ ⟨res f - ((1 + η : ℝ) : ℂ) • res u, mem_top hF _⟩).1 hg
  refine ⟨h1, h2, ?_⟩
  have k : ((5 / 4 + η : ℝ) : ℂ) • (⟨res u, mem_top hF _⟩ : F.space) =
      (1 / 4 : ℂ) • (⟨res u, mem_top hF _⟩ : F.space) + ((1 + η : ℝ) : ℂ) • (⟨res u, mem_top hF _⟩ : F.space) := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  rw [k, ← add_assoc, e]
  apply Subtype.ext
  simp only [Submodule.coe_add, Submodule.coe_smul]
  abel

/-- **The same in the waves**: the coefficient of the limit on the wave `ψ_j` is that of `f` divided by `γ_j² + 5/4 + η`. -/
theorem walls_coeff {c η : ℝ} (hc : 0 < c) (hη : 0 < η) {F : WaveFamily} (hF : F.space = ⊤) (hn : ∀ j, ‖F.vec j‖ = 1) {f : L2}
    (hf : RelOdd f) :
    ∃ u : L2, Tendsto (fun s => wave (qs c η s) f) atTop (𝓝 u) ∧ (∀ᵐ z, z ∉ bigTable → u z = 0) ∧
      ∀ j, F.basis.repr ⟨res u, mem_top hF _⟩ j = F.basis.repr ⟨res f, mem_top hF _⟩ j / ((F.γ j ^ 2 + 5 / 4 + η : ℝ) : ℂ) := by
  obtain ⟨u, hu, hz, h1, h2, e⟩ := walls_resolvent hc hη hF hn hf
  refine ⟨u, hu, hz, fun j => ?_⟩
  have hp : ((F.γ j ^ 2 + 5 / 4 + η : ℝ) : ℂ) ≠ 0 := by
    have : 0 < F.γ j ^ 2 + 5 / 4 + η := by positivity
    exact_mod_cast this.ne'
  rw [eq_div_iff hp, ← e]
  unfold WaveFamily.energy at h1 h2 ⊢
  rw [repr_add', repr_smul', repr_gen]
  show _ = (F.γ j : ℂ) * F.basis.repr (gen F.basis F.γ ⟨_, h1⟩) j + _
  rw [repr_gen]
  push_cast
  ring

/-- **The quantised table in one statement**: one complete family of normalised waves whose evolution has the self-adjoint, non-negative
generator `energy`, with `lapOp.closure = energy² + ¼`, and for which the walls of the quantised universe give the resolvent of `energy²`. -/
theorem quantised_table : ∃ (F : WaveFamily) (hF : F.space = ⊤), (∀ j, ‖F.vec j‖ = 1) ∧ IsSelfAdjoint F.energy ∧
    (∀ f : F.energy.domain, 0 ≤ (inner ℂ (f : F.space) (F.energy f)).re) ∧
    (∀ x y : F.space, ((x : H), (y : H)) ∈ lapOp.closure.graph ↔
      ∃ (h1 : x ∈ F.energy.domain) (h2 : F.energy ⟨x, h1⟩ ∈ F.energy.domain), F.energy ⟨_, h2⟩ + (1 / 4 : ℂ) • x = y) ∧
    ∀ {c η : ℝ}, 0 < c → 0 < η → ∀ {f : L2}, RelOdd f →
      ∃ u : L2, Tendsto (fun s => wave (qs c η s) f) atTop (𝓝 u) ∧ (∀ᵐ z, z ∉ bigTable → u z = 0) ∧
        ∃ (h1 : (⟨res u, mem_top hF _⟩ : F.space) ∈ F.energy.domain) (h2 : F.energy ⟨_, h1⟩ ∈ F.energy.domain),
          F.energy ⟨_, h2⟩ + ((5 / 4 + η : ℝ) : ℂ) • (⟨res u, mem_top hF _⟩ : F.space) = ⟨res f, mem_top hF _⟩ := by
  obtain ⟨F, hF, hn⟩ := exists_complete_normalised
  exact ⟨F, hF, hn, F.energy_isSelfAdjoint, F.energy_nonneg, generator_sq hF hn, fun hc hη _ hf => walls_resolvent hc hη hF hn hf⟩

/-- **Root I with the quantisation of the walls as a clause**: the 45 clauses of `RootI`, the quantised walls (`quantum_walls`), and the join
of the walls to the evolution (`quantised_table`). -/
theorem RootI_quantised : type_of% RootI ∧ type_of% @quantum_walls ∧ type_of% quantised_table :=
  ⟨RootI, @quantum_walls, quantised_table⟩

end RH.GravityLaw.Root

#print axioms RH.GravityLaw.Root.walls_resolvent
#print axioms RH.GravityLaw.Root.walls_coeff
#print axioms RH.GravityLaw.Root.quantised_table
#print axioms RH.GravityLaw.Root.RootI_quantised
