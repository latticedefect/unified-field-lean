import Vendor.Whole.Jan01.CuspBridge.TwistNorm

/-!
# The cusp bridge, part B4 (the twist, third piece): OpenAI's idèle norm `A.norm` is continuous

Tom, 2027-01-01: "do the bridge" (`dag/plans/2027-01-01_cusp_bridge_plan.md`, part B4).

What is proved here, for every number field `F`, `C : Completions F`, `A : Atlas C n` with `A.Sound`, with no hypothesis:
* `isOpen_integral`: the matrices whose entries and inverse entries are integral at every finite place form an open
  neighbourhood `W` of `1` in `MGL n (Adeles C)` (from Mathlib's `RestrictedProduct.isOpen_forall_mem`; OpenAI's integers are
  closed balls, open in an ultrametric field);
* `norm_eq_on_integral`: on `W`, `A.norm g = ∏_w ‖det g_w‖ ^ degree w`, the finite places contributing `1`;
* `continuous_norm`: **`A.norm` is continuous** (continuous at `1` from the last point, then everywhere by `anorm_mul`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge

open NumberField IsDedekindDomain Filter Topology Function Set
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

lemma norm_det_le_one {L : Type} [NormedField L] [IsUltrametricDist L] (M : Matrix (Fin n) (Fin n) L)
    (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  let N : Matrix (Fin n) (Fin n) (integers L) := fun i j => ⟨M i j, (mem_integers_iff _).2 (h i j)⟩
  have hM : M = (integers L).toSubring.subtype.mapMatrix N := by ext i j; rfl
  rw [hM, ← RingHom.map_det]
  exact (mem_integers_iff _).1 (N.det).2

lemma norm_det_eq_one {L : Type} [NormedField L] [IsUltrametricDist L] (k : GL (Fin n) L)
    (h : ∀ i j, ‖k.val i j‖ ≤ 1) (h' : ∀ i j, ‖(k⁻¹).val i j‖ ≤ 1) : ‖k.val.det‖ = 1 := by
  have h1 := norm_det_le_one _ h
  have h2 := norm_det_le_one _ h'
  have h3 : ‖k.val.det‖ * ‖(k⁻¹).val.det‖ = 1 := by
    rw [← norm_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, norm_one]
  nlinarith [norm_nonneg k.val.det, norm_nonneg (k⁻¹).val.det]

lemma isOpen_ring (v : Place F) : IsOpen (C.ring v : Set (C.K v)) := by
  rcases v with v | w
  · have : (C.ring (Place.finite v) : Set (C.K (Place.finite v))) = Metric.closedBall 0 1 := by
      ext y
      change y ∈ integers (C.K v.toPlace) ↔ _
      rw [mem_integers_iff, mem_closedBall_zero_iff]
    rw [this]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  · exact isOpen_univ

/-- The adèles integral at every place. -/
def integralAdeles : Set (Adeles C) := {x | ∀ v, x.1 v ∈ C.ring v}

lemma isOpen_integralAdeles : IsOpen (integralAdeles (C := C)) :=
  RestrictedProduct.isOpen_forall_mem isOpen_ring

/-- The matrices integral, with integral inverse, at every place. -/
def integralGL : Set (MGL n (Adeles C)) :=
  {g | ∀ i j, g.val i j ∈ integralAdeles ∧ (g⁻¹).val i j ∈ integralAdeles}

lemma isOpen_integral : IsOpen (integralGL (C := C) (n := n)) := by
  have : integralGL (C := C) (n := n) =
      ⋂ i, ⋂ j, ((fun g : MGL n (Adeles C) => g.val i j) ⁻¹' integralAdeles ∩
        (fun g : MGL n (Adeles C) => (g⁻¹).val i j) ⁻¹' integralAdeles) := by
    ext g; simp [integralGL, forall_and]
  rw [this]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => IsOpen.inter ?_ ?_
  · exact isOpen_integralAdeles.preimage (Units.continuous_val.matrix_elem i j)
  · exact isOpen_integralAdeles.preimage (Units.continuous_coe_inv.matrix_elem i j)

lemma one_mem_integral : (1 : MGL n (Adeles C)) ∈ integralGL := by
  intro i j
  rw [inv_one, and_self]
  intro v
  change (1 : Matrix (Fin n) (Fin n) (Adeles C)) i j v ∈ C.ring v
  rw [Matrix.one_apply]
  split_ifs
  · exact (C.ring v).one_mem
  · exact (C.ring v).zero_mem

variable (A : Atlas C n)

/-- The archimedean part of the norm. -/
def normInf (g : MGL n (Adeles C)) : ℝ :=
  ∏ w : InfinitePlace F, A.localNorm (Place.infinite w) (Atlas.projectMatrix C (Place.infinite w) g)

lemma continuous_normInf : Continuous (normInf A) := by
  refine continuous_finsetProd _ fun w _ => ?_
  have : (fun g : MGL n (Adeles C) => A.localNorm (Place.infinite w) (Atlas.projectMatrix C (Place.infinite w) g)) =
      fun g => ‖(g.val.map fun x : Adeles C => x (Place.infinite w)).det‖ ^ A.degree (Place.infinite w) := rfl
  rw [this]
  exact ((Continuous.matrix_map Units.continuous_val
    (RestrictedProduct.continuous_eval (Place.infinite w))).matrix_det.norm).pow _

lemma norm_eq_on_integral (hA : A.Sound) {g : MGL n (Adeles C)} (hg : g ∈ integralGL) :
    A.norm g = normInf A g := by
  rw [(hA.total g).2, finprod_place _ (hA.total g).1]
  have hfin : ∀ v : FinPlace F,
      A.localNorm (Place.finite v) (Atlas.projectMatrix C (Place.finite v) g) = 1 := by
    intro v
    rw [Atlas.localNorm]
    have hk : ∀ i j, ‖(Atlas.projectMatrix C (Place.finite v) g).val i j‖ ≤ 1 := fun i j =>
      (mem_integers_iff _).1 ((hg i j).1 (Place.finite v))
    have hk' : ∀ i j, ‖((Atlas.projectMatrix C (Place.finite v) g)⁻¹).val i j‖ ≤ 1 := fun i j => by
      rw [← map_inv]
      exact (mem_integers_iff _).1 ((hg i j).2 (Place.finite v))
    rw [norm_det_eq_one _ hk hk', one_pow]
  simp only [hfin, finprod_one, one_mul]
  rfl

/-- **OpenAI's idèle norm `A.norm` is continuous on `MGL n (Adeles C)`.** -/
theorem continuous_norm (hA : A.Sound) : Continuous A.norm := by
  have h1 : ContinuousAt A.norm 1 :=
    (continuous_normInf A).continuousAt.congr
      (Filter.mem_of_superset (isOpen_integral.mem_nhds one_mem_integral) fun g hg =>
        (norm_eq_on_integral A hA hg).symm)
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  have hfun : A.norm = fun g => A.norm g₀ * A.norm (g₀⁻¹ * g) :=
    funext fun g => by rw [← anorm_mul A hA, mul_inv_cancel_left]
  have hc : Continuous fun g : MGL n (Adeles C) => g₀⁻¹ * g := by
    have : (fun g : MGL n (Adeles C) => g₀⁻¹ * g) =
        fun g => (glEquiv C n).symm (glEquiv C n g₀⁻¹ * glEquiv C n g) :=
      funext fun g => by rw [← map_mul, ContinuousMulEquiv.symm_apply_apply]
    rw [this]
    exact (glEquiv C n).symm.continuous.comp (continuous_const.mul (glEquiv C n).continuous)
  rw [hfun]
  exact continuousAt_const.mul (ContinuousAt.comp_of_eq h1 hc.continuousAt (inv_mul_cancel g₀))

end RH.CuspBridge

#print axioms RH.CuspBridge.isOpen_integral
#print axioms RH.CuspBridge.norm_eq_on_integral
#print axioms RH.CuspBridge.continuous_norm
