import Vendor.Whole.Dec26.GeneratorSquare.Walls

/-!
# Every state in the domain of the Laplacian evolves by the Wheeler–DeWitt equation

Tom, 2026-12-26: "lets look at other parts of the lean here explore can we close an open issues", "Push, keep chasing".

`LIVE_PROOF.md` §1, "What stands between the tree and Root I with nothing left open", item 3, its second half: the evolution in `s` as a clause. `evolution_complete`
says that the evolution of a finite combination of waves, times `s^{−½}` at `τ = log s`, solves the Wheeler–DeWitt equation. Here it is for every state in the domain of
the closed Laplacian of the table, as an equation between vectors of `L²`.

* **`wheelerDeWitt_every`**: for `f` in the domain of `Δ = lapOp.closure`, `Φ(τ) = U(τ) f` is differentiable with `Φ' = −i U(τ) energy f`, that is differentiable with
  `Φ'' = −U(τ) energy² f`, and `Δ Φ(τ) = −Φ''(τ) + Φ(τ)/4`. So `(∂_τ² + Δ − ¼) Φ = 0` at every time: the Wheeler–DeWitt equation in `τ = log s`, with the Dirichlet
  condition of the walls, for every state of finite energy and not only for finite sums of waves.
* `laplacian_commutes`: the evolution keeps the domain of `Δ` and commutes with it.

**Triviality check.** The two derivatives are the tree's Schrödinger equation (`hasDerivAt_flow`) taken twice, and the last clause is `generator_sq` at each time.
The content is that the second-order equation of the quantised constraint and the first-order evolution of the waves are one, on the whole domain.

What is not here: that a solution of the whole equation in `s`, with the potential of the walls and not only their Dirichlet condition, follows this evolution at late
times (row B3 of `LIVE_PROOF.md`, "not stated"); `walls_resolvent` has the end of the walls' limit, and this file the evolution after it, but no theorem joins the two in time.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open Complex Set Filter RH.BilliardBound RH.GravityLaw.Evolution RH.GravityLaw.WaveBasis
open scoped Topology

/-- **The Wheeler–DeWitt equation for every state.** For a complete family of normalised waves and every state `f` in the domain of the closed
Laplacian of the table, the evolution `Φ(τ) = U(τ) f` has the derivative `−i U(τ) (energy f)`, that has the derivative `−U(τ) (energy (energy f))`,
and `Δ Φ(τ) = −Φ''(τ) + Φ(τ)/4`: `(∂_τ² + Δ − ¼) Φ = 0`, with `Δ = lapOp.closure`, at every time. -/
theorem wheelerDeWitt_every {F : WaveFamily} (hF : F.space = ⊤) (hn : ∀ j, ‖F.vec j‖ = 1) (f : F.space)
    (hf : (f : H) ∈ lapOp.closure.domain) (τ : ℝ) :
    ∃ (h1 : f ∈ F.energy.domain) (h2 : F.energy ⟨f, h1⟩ ∈ F.energy.domain),
      HasDerivAt (fun t => F.U t f) (-I • F.U τ (F.energy ⟨f, h1⟩)) τ ∧
      HasDerivAt (fun t => -I • F.U t (F.energy ⟨f, h1⟩)) (-(F.U τ (F.energy ⟨_, h2⟩))) τ ∧
      (((F.U τ f : F.space) : H), ((F.U τ (F.energy ⟨_, h2⟩) + (1 / 4 : ℂ) • F.U τ f : F.space) : H)) ∈ lapOp.closure.graph := by
  obtain ⟨h1, h2, -⟩ := (generator_sq hF hn f ⟨lapOp.closure ⟨f, hf⟩, mem_top hF _⟩).1 (lapOp.closure.mem_graph ⟨f, hf⟩)
  refine ⟨h1, h2, hasDerivAt_flow F.basis F.γ ⟨f, h1⟩ τ, ?_, ?_⟩
  · have h := (hasDerivAt_flow F.basis F.γ ⟨_, h2⟩ τ).const_smul (-I)
    refine h.congr_deriv ?_
    show -I • -I • flow F.basis F.γ τ (gen F.basis F.γ ⟨_, h2⟩) = -flow F.basis F.γ τ (gen F.basis F.γ ⟨_, h2⟩)
    rw [smul_smul, neg_mul_neg, I_mul_I, neg_one_smul]
  · obtain ⟨k1, e1⟩ := flow_mem_domain F.basis F.γ h1 τ
    obtain ⟨k2, e2⟩ := flow_mem_domain F.basis F.γ h2 τ
    have k3 : gen F.basis F.γ ⟨flow F.basis F.γ τ f, k1⟩ ∈ (gen F.basis F.γ).domain := by
      rw [e1]
      exact k2
    have e3 : gen F.basis F.γ ⟨_, k3⟩ = flow F.basis F.γ τ (gen F.basis F.γ ⟨_, h2⟩) := by
      have q : (⟨gen F.basis F.γ ⟨flow F.basis F.γ τ f, k1⟩, k3⟩ : (gen F.basis F.γ).domain) =
          ⟨flow F.basis F.γ τ (gen F.basis F.γ ⟨f, h1⟩), k2⟩ := Subtype.ext e1
      rw [q]
      exact e2
    refine (generator_sq hF hn (F.U τ f) _).2 ⟨k1, k3, ?_⟩
    show gen F.basis F.γ ⟨_, k3⟩ + (1 / 4 : ℂ) • flow F.basis F.γ τ f = flow F.basis F.γ τ (gen F.basis F.γ ⟨_, h2⟩) + (1 / 4 : ℂ) • flow F.basis F.γ τ f
    rw [e3]

/-- **The domain of the Laplacian is kept by the evolution**: if `f` is in it, so is `U(τ) f`, and `Δ U(τ) f = U(τ) Δ f`. -/
theorem laplacian_commutes {F : WaveFamily} (hF : F.space = ⊤) (hn : ∀ j, ‖F.vec j‖ = 1) (f : F.space)
    (hf : (f : H) ∈ lapOp.closure.domain) (τ : ℝ) :
    ∃ h : ((F.U τ f : F.space) : H) ∈ lapOp.closure.domain,
      lapOp.closure ⟨_, h⟩ = ((F.U τ ⟨lapOp.closure ⟨f, hf⟩, mem_top hF _⟩ : F.space) : H) := by
  obtain ⟨h1, h2, -, -, hg⟩ := wheelerDeWitt_every hF hn f hf τ
  obtain ⟨h1', h2', e0⟩ := (generator_sq hF hn f ⟨lapOp.closure ⟨f, hf⟩, mem_top hF _⟩).1 (lapOp.closure.mem_graph ⟨f, hf⟩)
  have hd := LinearPMap.mem_domain_of_mem_graph hg
  refine ⟨hd, ?_⟩
  rw [← (LinearPMap.image_iff hd).2 hg, ← e0, map_add, map_smul]
  try rfl

end RH.GravityLaw.Root

#print axioms RH.GravityLaw.Root.wheelerDeWitt_every
#print axioms RH.GravityLaw.Root.laplacian_commutes
