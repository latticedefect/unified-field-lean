import Vendor.Whole.Jan01.CuspBridge.Spherical

/-!
# Cusp bridge, part B5: at most one spherical line for `GL_n(K)` (part (c))

Tom, 2027-01-01: "do the bridge", "keep going". Plan: `dag/plans/2027-01-01_cusp_bridge_plan.md`, part B5.

For `K` a nontrivially normed ultrametric field with a uniformizer and `K₀ ⊆ GL_n(K)` given by OpenAI's `Sound.integral`
condition and **compact** (OpenAI's `Sound.compact`; without compactness the double cosets need not be finite unions of
cosets):

* (ii) `K0_isOpen`: `GL_n(O)` is open; `orbit_finite`: every `K₀`-orbit in `GL_n(K)/K₀` is finite (a compact set in a
  discrete space).
* `spherical_line_GL` (main, (c)): an irreducible unitary `σ : HilbRep (MGL n K)` has any two `K₀`-fixed vectors
  proportional: its `K₀`-fixed space is at most a line. The Hecke commutativity is `spherical_hecke_comm` (Gelfand's trick,
  from the Cartan decomposition).
* `atlas_spherical_line`: the same for OpenAI's local components at a finite place, with `A.K v`, from `Sound.integral`,
  `Sound.uniformizer`, `Sound.compact`: `A.Fixed v σ` is at most a line.

No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open scoped Matrix

namespace RH.CuspBridge

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] {n : ℕ}

/-- **`GL_n(O)` is open in `GL_n(K)`.** -/
theorem K0_isOpen : IsOpen (K0 K n : Set (MGL n K)) := by
  have e : (K0 K n : Set (MGL n K)) =
      ⋂ i : Fin n, ⋂ j : Fin n, ({g : MGL n K | g.val i j ∈ Metric.closedBall (0 : K) 1} ∩
        {g : MGL n K | (g⁻¹).val i j ∈ Metric.closedBall (0 : K) 1}) := by
    ext g
    simp only [SetLike.mem_coe, mem_K0_iff, Integral, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq,
      mem_closedBall_zero_iff]
    exact ⟨fun h i j => ⟨h.1 i j, h.2 i j⟩, fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩⟩
  rw [e]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
  have hb : IsOpen (Metric.closedBall (0 : K) 1) := IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  exact (hb.preimage (Units.continuous_val.matrix_elem i j)).inter
    (hb.preimage (Units.continuous_coe_inv.matrix_elem i j))

/-- **Every `K₀`-orbit in `GL_n(K)/K₀` is finite**, for compact `K₀ = GL_n(O)`. -/
theorem orbit_finite (K₀ : Subgroup (MGL n K)) (hK : ∀ g, g ∈ K₀ ↔ Integral g)
    (hc : IsCompact (K₀ : Set (MGL n K))) (g : MGL n K) :
    (MulAction.orbit K₀ (g : MGL n K ⧸ K₀)).Finite := by
  have hKe : K₀ = K0 K n := Subgroup.ext fun x => (hK x).trans (mem_K0_iff x).symm
  have hopen : IsOpen (K₀ : Set (MGL n K)) := by rw [hKe]; exact K0_isOpen
  haveI : DiscreteTopology (MGL n K ⧸ K₀) := QuotientGroup.discreteTopology hopen
  have himg : MulAction.orbit K₀ (g : MGL n K ⧸ K₀) =
      (fun k : MGL n K => (QuotientGroup.mk (k * g) : MGL n K ⧸ K₀)) '' (K₀ : Set (MGL n K)) := by
    ext y
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩; exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨⟨k, hk⟩, rfl⟩
  rw [himg]
  refine (hc.image ?_).finite_of_discrete
  exact QuotientGroup.continuous_mk.comp (continuous_id.mul continuous_const)

/-- **(c) At most one spherical line.** An irreducible unitary representation of `GL_n(K)` has any two `K₀`-fixed vectors
proportional, for `K₀ = GL_n(O)` compact. -/
theorem spherical_line_GL (K₀ : Subgroup (MGL n K)) (hK : ∀ g, g ∈ K₀ ↔ Integral g)
    (hc : IsCompact (K₀ : Set (MGL n K))) (ϖ : Kˣ) (hϖ : IsUnif ϖ) (σ : HilbRep (MGL n K)) (hU : σ.Unitary)
    (hI : σ.Irred) {u w : σ} (hu : ∀ k ∈ K₀, σ.ρ k u = u) (hw : ∀ k ∈ K₀, σ.ρ k w = w) (hne : u ≠ 0) :
    ∃ a : ℂ, w = a • u := by
  have hKe : K₀ = K0 K n := Subgroup.ext fun x => (hK x).trans (mem_K0_iff x).symm
  have hcomm : ∀ f f' : MGL n K → ℂ, BiInv K₀ f → BiInv K₀ f' → conv K₀ f f' = conv K₀ f' f := by
    subst hKe
    exact fun f f' hf hf' => spherical_hecke_comm ϖ hϖ hf hf'
  exact Spherical.spherical_line K₀ σ (orbit_finite K₀ hK hc) hcomm hU hI hu hw hne

/-- **OpenAI's local components have at most a line of spherical vectors.** For an `Atlas` with `Sound`, at a finite
place `v`, an irreducible unitary `σ : Local C n v` has any two `A.K v`-fixed vectors proportional. -/
theorem atlas_spherical_line {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ} (A : Atlas C n)
    (hA : A.Sound) (v : FinPlace F) (σ : Local C n v.toPlace) (hU : σ.Unitary) (hI : σ.Irred) {u w : σ}
    (hu : A.Fixed v σ u) (hw : A.Fixed v σ w) (hne : u ≠ 0) : ∃ a : ℂ, w = a • u := by
  obtain ⟨ϖ, h0, h1, _, h2⟩ := hA.uniformizer v
  exact spherical_line_GL (A.K v) (fun g => hA.integral v g) (hA.compact v)
    (Units.mk0 ϖ (norm_pos_iff.1 h0)) ⟨h1, h2⟩ σ hU hI hu hw hne

end RH.CuspBridge

#print axioms RH.CuspBridge.K0_isOpen
#print axioms RH.CuspBridge.orbit_finite
#print axioms RH.CuspBridge.spherical_line_GL
#print axioms RH.CuspBridge.atlas_spherical_line
