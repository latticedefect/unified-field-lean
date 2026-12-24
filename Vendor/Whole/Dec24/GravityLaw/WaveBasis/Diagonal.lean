import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# The operator `∑ λ_j c_j b_j` of a Hilbert basis is self-adjoint, and is the closure of any symmetric core

For a Hilbert basis `b` of a complex Hilbert space and real numbers `λ_j`:

* `diagOp b l`: the operator `v ↦ ∑ λ_j ⟨b_j, v⟩ b_j` on `{v | ∑ |λ_j ⟨b_j, v⟩|² < ∞}`.
* `mem_graph_diagOp`: `(v, w)` is in its graph exactly when `⟨b_j, w⟩ = λ_j ⟨b_j, v⟩` for all `j`.
* `diagOp_isSelfAdjoint`: it is self-adjoint.
* `closure_eq_diagOp`: a linear operator whose graph holds every `(b_j, λ_j b_j)` and lies in the graph of `diagOp b l`
  has closure `diagOp b l`.

On the proof path: with the basis of Hecke waves and `λ_j = s_j(1 − s_j)` it is the Wheeler–DeWitt operator of Hartnoll–Yang's
table, in `RH.GravityLaw.WaveBasis.closure_lapOp`.
-/

set_option autoImplicit false

namespace RH.GravityLaw.WaveBasis

open Topology Filter

open scoped ENNReal LinearPMap ComplexConjugate

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {ι : Type} (b : HilbertBasis ι ℂ V) (l : ι → ℝ)

/-- The vectors for which `∑ |λ_j ⟨b_j, v⟩|²` is finite. -/
def diagDom : Submodule ℂ V where
  carrier := {v | Memℓp (fun j => (l j : ℂ) * b.repr v j) 2}
  add_mem' := fun {v w} hv hw => by
    have e : (fun j => (l j : ℂ) * b.repr (v + w) j) =
        (fun j => (l j : ℂ) * b.repr v j) + fun j => (l j : ℂ) * b.repr w j := funext fun j => by simp [mul_add]
    show Memℓp _ 2
    rw [e]
    exact Memℓp.add hv hw
  zero_mem' := by
    have h : (fun j => (l j : ℂ) * b.repr (0 : V) j) = 0 := funext fun j => by simp
    show Memℓp _ 2
    rw [h]
    exact zero_memℓp
  smul_mem' := fun c v hv => by
    have e : (fun j => (l j : ℂ) * b.repr (c • v) j) = c • fun j => (l j : ℂ) * b.repr v j :=
      funext fun j => by simp [mul_left_comm]
    show Memℓp _ 2
    rw [e]
    exact Memℓp.const_smul hv c

/-- The vector `∑ λ_j ⟨b_j, v⟩ b_j`. -/
noncomputable def diagVec (v : diagDom b l) : V := b.repr.symm ⟨fun j => (l j : ℂ) * b.repr (v : V) j, v.2⟩

theorem diagVec_repr (v : diagDom b l) (j : ι) : b.repr (diagVec b l v) j = l j * b.repr (v : V) j := by
  rw [diagVec, LinearIsometryEquiv.apply_symm_apply]

/-- The operator `v ↦ ∑ λ_j ⟨b_j, v⟩ b_j` on the vectors for which `∑ |λ_j ⟨b_j, v⟩|²` is finite. -/
noncomputable def diagOp : V →ₗ.[ℂ] V where
  domain := diagDom b l
  toFun :=
    { toFun := diagVec b l
      map_add' := fun v w => by
        apply b.repr.injective
        ext j
        rw [diagVec_repr, map_add, lp.coeFn_add, Pi.add_apply, diagVec_repr, diagVec_repr, Submodule.coe_add, map_add,
          lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun c v => by
        apply b.repr.injective
        ext j
        rw [diagVec_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, diagVec_repr, Submodule.coe_smul, map_smul,
          lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, RingHom.id_apply, mul_left_comm] }

theorem mem_diagOp_domain (v : V) : v ∈ (diagOp b l).domain ↔ Summable fun j => ‖(l j : ℂ) * b.repr v j‖ ^ 2 := by
  show Memℓp _ 2 ↔ _
  constructor
  · intro h
    simpa using h.summable (by norm_num)
  · intro h
    exact memℓp_gen (by simpa using h)

theorem diagOp_repr (v : (diagOp b l).domain) (j : ι) : b.repr (diagOp b l v) j = l j * b.repr (v : V) j :=
  diagVec_repr b l v j

/-- `diagOp b l v = ∑_j λ_j ⟨b_j, v⟩ b_j`. -/
theorem diagOp_hasSum (v : (diagOp b l).domain) : HasSum (fun j => ((l j : ℂ) * b.repr (v : V) j) • b j) (diagOp b l v) := by
  have h := b.hasSum_repr (diagOp b l v)
  simpa only [diagOp_repr] using h

theorem mem_graph_diagOp (x : V × V) : x ∈ (diagOp b l).graph ↔ ∀ j, b.repr x.2 j = l j * b.repr x.1 j := by
  rw [LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨y, h1, h2⟩ j
    rw [← h1, ← h2, diagOp_repr]
  · intro h
    have hm : x.1 ∈ (diagOp b l).domain := by
      show Memℓp _ 2
      rw [← (funext h : (fun j => b.repr x.2 j) = _)]
      exact lp.memℓp _
    refine ⟨⟨x.1, hm⟩, rfl, ?_⟩
    apply b.repr.injective
    ext j
    rw [diagOp_repr, h]

theorem repr_self_apply (i j : ι) [Decidable (i = j)] : b.repr (b i) j = if i = j then 1 else 0 := by
  classical
  rw [b.repr_apply_apply]
  have := orthonormal_iff_ite.1 b.orthonormal j i
  rw [this]
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

theorem basis_mem_graph (i : ι) : (b i, (l i : ℂ) • b i) ∈ (diagOp b l).graph := by
  classical
  rw [mem_graph_diagOp]
  intro j
  simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  by_cases h : i = j
  · rw [h]
  · rw [repr_self_apply, if_neg h]; simp

theorem isClosed_graph_diagOp : IsClosed ((diagOp b l).graph : Set (V × V)) := by
  have h : ((diagOp b l).graph : Set (V × V)) =
      ⋂ j, {x : V × V | inner ℂ (b j) x.2 = (l j : ℂ) * inner ℂ (b j) x.1} := by
    ext x
    simp only [SetLike.mem_coe, mem_graph_diagOp, Set.mem_iInter, Set.mem_ofPred_eq, b.repr_apply_apply]
  rw [h]
  refine isClosed_iInter fun j => isClosed_eq ?_ ?_
  · exact continuous_const.inner continuous_snd
  · exact continuous_const.mul (continuous_const.inner continuous_fst)

/-- A submodule that holds every `(b_j, λ_j b_j)` is dense in the graph of `diagOp b l`. -/
theorem graph_le_closure {g : Submodule ℂ (V × V)} (h : ∀ j, (b j, (l j : ℂ) • b j) ∈ g) {x : V × V}
    (hx : x ∈ (diagOp b l).graph) : x ∈ g.topologicalClosure := by
  rw [mem_graph_diagOp] at hx
  have h1 := b.hasSum_repr x.1
  have h2 := b.hasSum_repr x.2
  have h3 : HasSum (fun j => (b.repr x.1 j • b j, b.repr x.2 j • b j)) x := h1.prodMk h2
  refine mem_closure_of_tendsto h3 (Eventually.of_forall fun F => ?_)
  refine Submodule.sum_mem _ fun j _ => ?_
  have h4 : (b.repr x.1 j • b j, b.repr x.2 j • b j) = b.repr x.1 j • (b j, (l j : ℂ) • b j) := by
    rw [hx, Prod.smul_mk, smul_smul, mul_comm]
  rw [h4]
  exact g.smul_mem _ (h j)

/-- **The closure of a core.** -/
theorem closure_eq_diagOp {T : V →ₗ.[ℂ] V} (h : ∀ j, (b j, (l j : ℂ) • b j) ∈ T.graph)
    (hle : T.graph ≤ (diagOp b l).graph) : T.IsClosable ∧ T.closure = diagOp b l := by
  have hcl : (diagOp b l).IsClosed := isClosed_graph_diagOp b l
  have hT : T.IsClosable := hcl.isClosable.leIsClosable (LinearPMap.le_of_le_graph hle)
  refine ⟨hT, LinearPMap.eq_of_eq_graph ?_⟩
  rw [← hT.graph_closure_eq_closure_graph]
  refine le_antisymm (Submodule.topologicalClosure_minimal _ hle hcl) fun x hx => graph_le_closure b l h hx

theorem dense_diagOp_domain : Dense ((diagOp b l).domain : Set V) := by
  have h : Submodule.span ℂ (Set.range b) ≤ (diagOp b l).domain := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact LinearPMap.mem_domain_of_mem_graph (basis_mem_graph b l j)
  have h2 := b.dense_span
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact top_le_iff.1 (h2.ge.trans (Submodule.topologicalClosure_mono h))

/-- **The operator of the expansion is self-adjoint** on its natural domain. -/
theorem diagOp_isSelfAdjoint [CompleteSpace V] : IsSelfAdjoint (diagOp b l) := by
  have hd := dense_diagOp_domain b l
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm (LinearPMap.le_of_le_graph fun x hx => ?_) ?_
  · obtain ⟨y, h1, h2⟩ := (LinearPMap.mem_graph_iff _).1 hx
    rw [mem_graph_diagOp]
    intro j
    obtain ⟨u, h3, h4⟩ := (LinearPMap.mem_graph_iff _).1 (basis_mem_graph b l j)
    have h5 := LinearPMap.adjoint_isFormalAdjoint hd y u
    simp only at h3 h4
    rw [h3, h4, h1, h2, inner_smul_right] at h5
    have h6 := congrArg conj h5
    rw [map_mul, inner_conj_symm, inner_conj_symm, Complex.conj_ofReal] at h6
    rw [b.repr_apply_apply, b.repr_apply_apply]
    exact h6
  · refine LinearPMap.IsFormalAdjoint.le_adjoint hd fun x y => ?_
    rw [← b.repr.inner_map_map, ← b.repr.inner_map_map, lp.inner_eq_tsum, lp.inner_eq_tsum]
    refine tsum_congr fun j => ?_
    rw [diagOp_repr, diagOp_repr]
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring

end RH.GravityLaw.WaveBasis
