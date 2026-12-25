import Vendor.Whole.Dec24.GravityLaw.FormFlow.Unique
import Vendor.Whole.Dec24.GravityLaw.FormFlow.Galerkin
import Vendor.Whole.Dec24.GravityLaw.FormFlow.Flow

/-!
# A form that depends on the time has a unitary evolution, with no basis of eigenvectors

`FSys.exists_flow`: for every `Y : FSys Q H` (`FormFlow/Basic.lean`) there are unitary operators `V τ σ` of `H` with `V τ τ = 1`, `V τ σ V σ ρ = V τ ρ`,
continuous in `τ`, and `d/dt ⟪j φ, V t σ x⟫ = −i r(t) ⟪g₀ + ε(t) g₁ − (1 + l(t)) j φ, V t σ x⟫` for every state `x` and every `φ` of the form domain whose forms
`⟪·, φ⟫` and `⟪·, B φ⟫` are given by vectors `g₀`, `g₁` of `H`. This is the conclusion of `RH.GravityLaw.Root.Sys.exists_flow`, without its Hilbert basis of
eigenvectors, without `B ≥ 0` and with couplings of either sign, as long as the form stays positive (`FSys.coer`).

It is the join of three files:
* `FormFlow/Unique.lean`, `FSys.unique`: a solution in the energy class that vanishes at one time vanishes at all times.
* `FormFlow/Galerkin.lean`, `FSys.exists_sol`: through every vector of the form domain at every time there is a solution in the energy class, a weak limit of
  solutions of finite systems, and its norm in `H` is never more than at that time.
* `FormFlow/Flow.lean`, `FSys.hasFlow_of`: the two give the unitary evolution.

What is not here: that the evolution is the only one with these properties among all unitary families (uniqueness is proved in the energy class, for the
solutions through vectors of the form domain); the domain of the Hamiltonian at each time.

On the proof path: the evolution of the lattice whose points are in the half-plane (`UnfoldedFlow.lean`).
-/

set_option autoImplicit false

namespace RH.GravityLaw.FormFlow

variable {Q H : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] [CompleteSpace Q] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A form that depends on the time has a unitary evolution**, with no basis of eigenvectors asked. -/
theorem FSys.exists_flow (Y : FSys Q H) : Y.HasFlow := Y.hasFlow_of Y.unique Y.exists_sol

end RH.GravityLaw.FormFlow
