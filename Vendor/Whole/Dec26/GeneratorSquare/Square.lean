import Vendor.Whole.Dec24.GravityLaw.Root.Complete

/-!
# The square of the generator is the Laplacian less a quarter, as operators

Tom, 2026-12-26: "lets look at other parts of the lean here explore can we close an open issues".

`LIVE_PROOF.md` §1, "What stands between the tree and Root I with nothing left open", item 4: `generator² = hypLap − ¼` as an operator identity.
The tree had it on finite combinations of waves (`RH.GravityLaw.Evolution.WaveFamily.energy_energy`), and the check of the evolution module left it there.
Here it is on all of `L²` of the table, with the natural domain of the square.

* `gen_sq_graph`: on any Hilbert basis with frequencies `γ_j ≥ 1`, the diagonal operator with entries `c + γ_j²` (`RH.GravityLaw.WaveBasis.diagOp`) has the graph of
  `gen² + c`, where `gen` is the diagonal operator with entries `γ_j` (`RH.GravityLaw.Evolution.gen`) and the square has the domain `{x ∈ dom gen : gen x ∈ dom gen}`.
* **`generator_sq`**: for every family of normalised waves whose closed span is all of `L²` of the tile, `(x, y)` is in the graph of the closed Laplacian `lapOp.closure`
  exactly when `x` is in the domain of the generator `energy`, so is `energy x`, and `energy (energy x) + x/4 = y`. So `lapOp.closure = energy² + ¼` as operators, domains
  included, and the generator of the evolution in the time `log s` is the positive square root of the Laplacian less a quarter.
* `exists_complete_normalised`, **`evolution_generator`**: such a family exists, with the generator self-adjoint and non-negative and the closed Laplacian self-adjoint.

**Triviality check.** Both operators are diagonal in the same basis of waves, the Laplacian by `RH.GravityLaw.WaveBasis.closure_lapOp`, the generator by its definition, so the identity
is a statement about coefficients: `μ_j = ¼ + γ_j²`. The content is in the domains: a vector whose coefficients times `¼ + γ_j²` are square-summable has its coefficients times `γ_j`
square-summable too, because `γ_j ≥ √(4π² − ¼) ≥ 1`. Nothing about the waves themselves is new.

What is not here: families whose waves are not normalised (a nonzero multiple of a Hecke wave is a Hecke wave, but the tree has no lemma for it, and `exists_complete_family` builds a
normalised one); the even sector, with the Eisenstein series; the evolution in `s` itself as a clause (item 3 of the same list).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Root

open Complex Set MeasureTheory RH.BilliardBound RH.GravityLaw.Evolution RH.GravityLaw.WaveBasis
open UpperHalfPlane hiding I
open scoped InnerProductSpace ComplexConjugate ENNReal

/-! ## 1. On any Hilbert basis -/

/-- **A diagonal operator with entries `c + γ_j²` is the square of the one with entries `γ_j`, plus `c`**, with the natural domain of the square:
`f` and its image in the domain. For frequencies at least `1`. -/
theorem gen_sq_graph {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (b : HilbertBasis ℕ ℂ E) (γ : ℕ → ℝ)
    (hγ : ∀ j, 1 ≤ γ j) (c : ℝ) (f g : E) :
    (f, g) ∈ (diagOp b fun j => c + γ j ^ 2).graph ↔
      ∃ (h1 : f ∈ (gen b γ).domain) (h2 : gen b γ ⟨f, h1⟩ ∈ (gen b γ).domain), gen b γ ⟨_, h2⟩ + (c : ℂ) • f = g := by
  rw [mem_graph_diagOp]
  constructor
  · intro h
    have h' : ∀ j, b.repr g j = ((c + γ j ^ 2 : ℝ) : ℂ) * b.repr f j := h
    have hg : ∀ j, b.repr (g - (c : ℂ) • f) j = ((γ j : ℂ) * (γ j : ℂ)) * b.repr f j := fun j => by
      rw [map_sub, map_smul, lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h' j]
      push_cast
      ring
    have h1 : f ∈ (gen b γ).domain := by
      rw [mem_gen_domain]
      apply memℓp_gen
      have hs := (lp.memℓp (b.repr (g - (c : ℂ) • f))).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)
      refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hs
      rw [hg j]
      refine Real.rpow_le_rpow (norm_nonneg _) ?_ (by norm_num)
      have h0 := hγ j
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have : γ j ≤ γ j * γ j := by nlinarith
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    obtain ⟨h2, e2⟩ := gen_of_coef b γ (f := gen b γ ⟨f, h1⟩) (g := g - (c : ℂ) • f) fun j => by
      rw [hg j, repr_gen]
      ring
    exact ⟨h1, h2, by rw [e2, sub_add_cancel]⟩
  · rintro ⟨h1, h2, e⟩ j
    show b.repr g j = ((c + γ j ^ 2 : ℝ) : ℂ) * b.repr f j
    rw [← e, repr_add', repr_smul', repr_gen]
    show (γ j : ℂ) * b.repr (gen b γ ⟨f, h1⟩) j + (c : ℂ) * b.repr f j = _
    rw [repr_gen]
    push_cast
    ring

/-! ## 2. For the evolution of the waves -/

theorem one_le_gap : 1 ≤ √(4 * Real.pi ^ 2 - 1 / 4) :=
  Real.one_le_sqrt.2 (by nlinarith [Real.pi_gt_three])

/-- **The square of the generator is the Laplacian less a quarter, as operators.** For a complete family of normalised waves, a pair
`(x, y)` is in the graph of the closed Laplacian of the table (`lapOp.closure`, self-adjoint by `lapOp_essentially_selfAdjoint`) exactly
when `x` is in the domain of the generator, its image is too, and `energy (energy x) + x/4 = y`. -/
theorem generator_sq {F : WaveFamily} (hF : F.space = ⊤) (hn : ∀ j, ‖F.vec j‖ = 1) (x y : F.space) :
    ((x : H), (y : H)) ∈ lapOp.closure.graph ↔
      ∃ (h1 : x ∈ F.energy.domain) (h2 : F.energy ⟨x, h1⟩ ∈ F.energy.domain), F.energy ⟨_, h2⟩ + (1 / 4 : ℂ) • x = y := by
  have hv : ∀ j, ((F.basis j : F.space) : H) = F.vec j := fun j => by
    rw [F.basis_apply, WaveFamily.unitVec, Submodule.coe_smul, hn j]
    simp [WaveFamily.vecK]
  have hon : Orthonormal ℂ F.vec := by
    have h := F.basis.orthonormal.comp_linearIsometry F.space.subtypeₗᵢ
    have e : (F.space.subtypeₗᵢ ∘ fun j => F.basis j) = F.vec := funext fun j => hv j
    rwa [e] at h
  have hsp : ⊤ ≤ (Submodule.span ℂ (Set.range F.vec)).topologicalClosure := by
    have e : (Submodule.span ℂ (Set.range F.vec)).topologicalClosure = F.space := rfl
    rw [e, hF]
  let B : HilbertBasis ℕ ℂ H := HilbertBasis.mk hon hsp
  have hB : ∀ j, B j = F.vec j := fun j => by
    show (HilbertBasis.mk hon hsp : ℕ → H) j = F.vec j
    rw [HilbertBasis.coe_mk]
  have hwb : IsWaveBasis B F.ψ (fun j => 1 / 2 + (F.γ j : ℂ) * I) F.lam := fun j => ⟨F.wave j, by rw [hB]; exact F.vec_ae j⟩
  obtain ⟨-, hcl⟩ := closure_lapOp hwb
  have e : (fun j => 1 / 4 + ((1 / 2 + (F.γ j : ℂ) * I).im) ^ 2) = fun j => (1 / 4 : ℝ) + F.γ j ^ 2 := by
    funext j
    simp
  have hr : ∀ (z : F.space) (j : ℕ), B.repr (z : H) j = F.basis.repr z j := fun z j => by
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, hB, ← hv, Submodule.coe_inner]
  have key := gen_sq_graph F.basis F.γ (fun j => one_le_gap.trans (F.gap_le j)) (1 / 4) x y
  rw [mem_graph_diagOp] at key
  have c4 : (((1 / 4 : ℝ)) : ℂ) = 1 / 4 := by push_cast; ring
  rw [c4] at key
  rw [hcl, e, mem_graph_diagOp]
  simp only [hr]
  exact key

/-- There is a complete family of normalised waves. -/
theorem exists_complete_normalised : ∃ F : WaveFamily, F.space = ⊤ ∧ ∀ j, ‖F.vec j‖ = 1 := by
  obtain ⟨b, ψ, s, lam, hb, -⟩ := WaveBasis.exists_waveBasis
  have ho : ∀ i j, i ≠ j → ∫ z in tile, conj (ψ i z) * ψ j z = 0 := fun i j hij => by
    have h := inner_eq (b i) (b j) (hb i).rep (hb j).rep
    rw [b.orthonormal.2 hij] at h
    rw [h]
    exact integral_congr_ae (ae_of_all _ fun z => mul_comm _ _)
  let F := WaveFamily.ofSeq (fun j => (hb j).wave) ho
  have hv : F.vec = b := funext fun j => Lp.ext ((F.vec_ae j).trans (hb j).rep.symm)
  refine ⟨F, ?_, fun j => by rw [hv]; exact b.orthonormal.1 j⟩
  rw [WaveFamily.space, hv]
  exact b.dense_span

/-- **The evolution of every state on the table, with its generator the positive square root of the Laplacian less a quarter.** -/
theorem evolution_generator : ∃ F : WaveFamily, F.space = ⊤ ∧ (∀ j, √(4 * Real.pi ^ 2 - 1 / 4) ≤ F.γ j) ∧
    IsSelfAdjoint F.energy ∧ (∀ f : F.energy.domain, 0 ≤ (⟪(f : F.space), F.energy f⟫_ℂ).re) ∧ IsSelfAdjoint lapOp.closure ∧
    ∀ x y : F.space, ((x : H), (y : H)) ∈ lapOp.closure.graph ↔
      ∃ (h1 : x ∈ F.energy.domain) (h2 : F.energy ⟨x, h1⟩ ∈ F.energy.domain), F.energy ⟨_, h2⟩ + (1 / 4 : ℂ) • x = y := by
  obtain ⟨F, hF, hn⟩ := exists_complete_normalised
  exact ⟨F, hF, F.gap_le, F.energy_isSelfAdjoint, F.energy_nonneg, lapOp_essentially_selfAdjoint.1, generator_sq hF hn⟩

end RH.GravityLaw.Root

#print axioms RH.GravityLaw.Root.gen_sq_graph
#print axioms RH.GravityLaw.Root.generator_sq
#print axioms RH.GravityLaw.Root.exists_complete_normalised
#print axioms RH.GravityLaw.Root.evolution_generator
