import Mathlib
import Vendor.Whole.Dec24.NiemeierClasses.RootClasses24

/-!
# The class of a lattice from explicit simple roots

Tom, 2026-12-24 (the Niemeier job, item 4, step 2). For a list `cs` of components, `diagOf cs` is the orthogonal sum of
their diagrams (`decomp_diagOf`). A certificate (`FrameCert`) for a lattice `A` is a family of vectors of `A`, one per node,
with Gram matrix `2 C` (`C` the Cartan matrix of `diagOf cs`) and an integer matrix `M` with `C M = d · 1`, `d ≠ 0`; all
of it is checked one entry at a time by the kernel. Then:

* `ncard_roots_decomp`: a positive-definite diagram with a decomposition has `Σ c.roots` roots.
* **`FrameCert.numClasses`**: if `A` is even unimodular with `Σ c.roots` roots, its roots are those of the frame and
  `numClasses (rootsOf24 A) = cs.length`.
* **`FrameCert.rootClass`**: so, when `cs` is a permutation of the components of class `i` and `N = 24 hᵢ`,
  `rootClass A i`.
-/

set_option autoImplicit false

namespace RH.NiemeierClasses

open Matrix RH.WittRoots RH.WittRoots.Diagram RH.Rank24Ladder RH.Rank24Ladder.RootComp
open RH.PlaneJoins (rL)

/-- The total rank. -/
def rkL : List RootComp → ℕ
  | [] => 0
  | c :: cs => c.rank + rkL cs

/-- The empty diagram. -/
def emptyDiag : Diagram 0 := ⟨fun _ _ => false, fun _ _ => rfl, fun _ => rfl⟩

/-- **The diagram of a list of components.** -/
def diagOf : (cs : List RootComp) → Diagram (rkL cs)
  | [] => emptyDiag
  | c :: cs => sumD (compDiag c) (diagOf cs)

theorem decomp_diagOf : ∀ cs : List RootComp, Decomp (diagOf cs) cs
  | [] => Decomp.nil _
  | c :: cs => by
    have h := Decomp.split (diagOf (c :: cs)) (compDiag c) (diagOf cs) (Equiv.refl _) (fun _ _ => rfl) [c] cs
      (Decomp.single (compDiag c) c (Equiv.refl _) (fun _ _ => rfl)) (decomp_diagOf cs)
    simpa using h

/-- **A positive-definite diagram with a decomposition has `Σ c.roots` roots.** -/
theorem ncard_roots_decomp {m : ℕ} {D : Diagram m} {cs : List RootComp} (hdec : Decomp D cs) :
    D.PosDef → (∀ c ∈ cs, compValid c) → D.roots.Finite ∧ D.roots.ncard = (cs.map RootComp.roots).sum := by
  induction hdec with
  | nil D' => intro _ _; rw [roots_empty]; simp
  | single D' c e h =>
    intro hD hv
    have hcv := hv c (List.mem_singleton_self c)
    have hne : c ≠ RootComp.D 0 ∧ c ≠ RootComp.D 1 := by
      constructor <;> rintro rfl <;> simp [compValid] at hcv
    have hc := roots_compDiag c hne (h.posDef hD)
    refine ⟨h.finite_iff.1 hc.1, ?_⟩
    rw [← h.ncard, hc.2]
    simp
  | split D' D1 D2 e h cs1 cs2 _ _ ih1 ih2 =>
    intro hD hv
    obtain ⟨hP, hQ⟩ := posDef_of_sumD (h.posDef hD)
    obtain ⟨f1, n1⟩ := ih1 hP fun c hc => hv c (List.mem_append_left _ hc)
    obtain ⟨f2, n2⟩ := ih2 hQ fun c hc => hv c (List.mem_append_right _ hc)
    obtain ⟨fS, cS⟩ := card_sumD hP hQ f1 f2
    refine ⟨h.finite_iff.1 fS, ?_⟩
    rw [← h.ncard, cS, n1, n2]
    simp

theorem class_rootCount (i : Fin 24) : (niemeier.get i).rootCount = 24 * (niemeier.get i).coxeter :=
  niemeier_roots _ (List.get_mem _ _)

/-- **A certificate**: vectors of `A` with Gram matrix `2 C`, and `C M = d · 1`. -/
structure FrameCert (A : AddSubgroup V24) (cs : List RootComp) where
  α : Fin (rkL cs) → V24
  mem : ∀ i, α i ∈ A
  gram : ∀ i j, α i ⬝ᵥ α j = 2 * ((diagOf cs).cartan i j : ℚ)
  M : Matrix (Fin (rkL cs)) (Fin (rkL cs)) ℤ
  d : ℤ
  hd : d ≠ 0
  inv : (diagOf cs).cartan * M = d • (1 : Matrix (Fin (rkL cs)) (Fin (rkL cs)) ℤ)

namespace FrameCert

variable {A : AddSubgroup V24} {cs : List RootComp} (C : FrameCert A cs)
include C

theorem indep : LinearIndependent ℚ C.α := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set K : Matrix (Fin (rkL cs)) (Fin (rkL cs)) ℚ := (diagOf cs).cartan.map (Int.castRingHom ℚ) with hKdef
  set Mq : Matrix (Fin (rkL cs)) (Fin (rkL cs)) ℚ := C.M.map (Int.castRingHom ℚ) with hMdef
  have hK : K * Mq = (C.d : ℚ) • 1 := by
    have := congrArg (fun X => X.map (Int.castRingHom ℚ)) C.inv
    rw [Matrix.map_mul] at this
    rw [this]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have hdq : (C.d : ℚ) ≠ 0 := by exact_mod_cast C.hd
  have hK' : Mq * K = (C.d : ℚ) • 1 := by
    have h1 : K * ((C.d : ℚ)⁻¹ • Mq) = 1 := by rw [Matrix.mul_smul, hK, smul_smul, inv_mul_cancel₀ hdq, one_smul]
    have h2 := mul_eq_one_comm.1 h1
    rw [Matrix.smul_mul] at h2
    calc Mq * K = (C.d : ℚ) • ((C.d : ℚ)⁻¹ • (Mq * K)) := by rw [smul_smul, mul_inv_cancel₀ hdq, one_smul]
      _ = (C.d : ℚ) • 1 := by rw [h2]
  have hKg : K *ᵥ g = 0 := by
    funext j
    have h0 := congrArg (fun x => x ⬝ᵥ C.α j) hg
    simp only [sum_dotProduct, smul_dotProduct, C.gram, smul_eq_mul, zero_dotProduct] at h0
    have h2 : (K *ᵥ g) j = (1 / 2) * ∑ x, g x * (2 * ((diagOf cs).cartan x j : ℚ)) := by
      simp only [mulVec, dotProduct, hKdef, Matrix.map_apply, eq_intCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(diagOf cs).cartan_symm i j]
      ring
    rw [h2, h0, mul_zero]
    rfl
  have : (C.d : ℚ) • g = 0 := by
    rw [← one_mulVec g, ← smul_mulVec, ← hK', ← mulVec_mulVec, hKg, mulVec_zero]
  intro i
  have := congrFun this i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
  exact this.resolve_left hdq

/-- The frame of the certificate. -/
def frame : Frame24 (rkL cs) := ⟨C.α, diagOf cs, C.gram, C.indep⟩

theorem frame_R_sub : C.frame.R ⊆ rootsOf24 A := by
  rintro _ ⟨c, hc, rfl⟩
  refine ⟨?_, C.frame.norm_of_mem_R ⟨c, hc, rfl⟩⟩
  exact AddSubgroup.sum_mem _ fun i _ => by
    rw [Int.cast_smul_eq_zsmul]; exact A.zsmul_mem (C.mem i) (c i)

/-- **The roots of `A` are those of the frame**, and its classes are the components. -/
theorem numClasses (hA : GoodLatN A) (hv : ∀ c ∈ cs, compValid c) (hN : rL A 1 = (cs.map RootComp.roots).sum) :
    rootsOf24 A = C.frame.R ∧ RH.NiemeierClasses.numClasses (rootsOf24 A) = cs.length := by
  obtain ⟨hf, hn⟩ := ncard_roots_decomp (decomp_diagOf cs) C.frame.posDef hv
  have hR : rootsOf24 A = C.frame.R := by
    refine (Set.eq_of_subset_of_ncard_le C.frame_R_sub ?_ (rootsOf_finite hA)).symm
    rw [ncard_rootsOf24, hN, C.frame.ncard_R]
    exact hn.ge
  exact ⟨hR, by rw [hR]; exact numClasses_decomp (decomp_diagOf cs) hv C.frame rfl hf⟩

/-- **The class of `A`.** -/
theorem rootClass (hA : GoodLatN A) {i : Fin 24} (hi : i ≠ 23) (hperm : cs.Perm (niemeier.get i).comps)
    (hN : rL A 1 = 24 * (niemeier.get i).coxeter) : RH.NiemeierClasses.rootClass A i := by
  have hv : ∀ c ∈ cs, compValid c := fun c hc => table_valid i c (hperm.subset hc)
  have hsum : rL A 1 = (cs.map RootComp.roots).sum := by
    have h := class_rootCount i
    unfold NiemeierClass.rootCount at h
    rw [hN, ← h]
    exact ((hperm.map RootComp.roots).sum_eq).symm
  have h2 : RH.NiemeierClasses.numClasses (rootsOf24 A) = cs.length := (FrameCert.numClasses C hA hv hsum).2
  exact ⟨hi, hN, h2.trans hperm.length_eq⟩

end FrameCert

end RH.NiemeierClasses

#print axioms RH.NiemeierClasses.decomp_diagOf
#print axioms RH.NiemeierClasses.ncard_roots_decomp
#print axioms RH.NiemeierClasses.FrameCert.indep
#print axioms RH.NiemeierClasses.FrameCert.numClasses
#print axioms RH.NiemeierClasses.FrameCert.rootClass
