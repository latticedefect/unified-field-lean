import Vendor.Whole.Jan01.CuspBridge.Weil
import Vendor.Whole.Jan01.CuspBridge.CuspTransfer

/-!
# The cusp bridge, M1 (second part): OpenAI's adeles are locally compact and `GL_n(F)` is discrete in them

Tom, 2027-01-01: "keep going" (M1 items 1–2 of the B4 report, `dag/plans/2027-01-01_cusp_bridge_plan.md`).

Joined by name, not re-proved: second countability (`RH.CuspBridge.secondCountable_MGL`, `CuspTransfer.lean`), local
compactness of `𝔸_F` (`GroundTheory.Global.locallyCompactSpace_adeleRing`) and discreteness of `F` in `𝔸_F`
(`GroundTheory.Global.discreteTopology_principalSubgroup`), both from Alpöge's ground theory (`Ports/AlpogeRow0b`).

Proved here, for every number field `F`, every `C : Completions F`, with no hypothesis:
* `adeleHomeo C : Adeles C ≃ₜ Ad F` (part B2 as a homeomorphism); `locallyCompact_adeles`, and `MGL n (Adeles C)` is
  locally compact (`locallyCompact_mgl`) and Hausdorff (`t2_mgl`).
* For `A : Atlas C n` with `A.Sound`: **`F` is discrete in OpenAI's adeles** (`rational_discrete`: an open `U ∋ 0` with
  `A.diag x ∈ U → x = 0`), and **`GL_n(F)` is discrete in `GL_n(Adeles C)`** (`rational_range_nhd`).

Not here (see the report): discreteness modulo the split centre (needs `A.norm` continuous and trivial on `GL_n(F)`, being proved in
`Twist.lean` as `continuous_norm`, `norm_rational`), and the identification `A.Space ≅ (G ⧸ Z) ⧸ Γ'`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge.WeilTop

open NumberField IsDedekindDomain Filter Topology Set
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open RH.GLnGalois.RamanujanSelberg

variable {F : Type} [Field F] [NumberField F] (C : Completions F)

/-- Part B2 as a homeomorphism. -/
def adeleHomeo : Adeles C ≃ₜ Ad F where
  toEquiv := (adeleEquiv C).toEquiv
  continuous_toFun := continuous_adeleEquiv C
  continuous_invFun := continuous_adeleEquiv_symm C

instance locallyCompact_adeles : LocallyCompactSpace (Adeles C) :=
  (adeleHomeo C).isClosedEmbedding.locallyCompactSpace

instance locallyCompact_mgl (n : ℕ) : LocallyCompactSpace (MGL n (Adeles C)) := by
  have : LocallyCompactSpace (Matrix (Fin n) (Fin n) (Ad F)) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → Ad F))
  have : LocallyCompactSpace (G F n) := inferInstance
  exact (glEquiv C n).toHomeomorph.isClosedEmbedding.locallyCompactSpace

lemma isOpen_ring (v : Place F) : IsOpen (C.ring v : Set (C.K v)) := by
  rcases v with v | w
  · have : (C.ring (Place.finite v) : Set (C.K (Place.finite v))) = Metric.closedBall 0 1 := by
      ext y
      change y ∈ integers (C.K v.toPlace) ↔ _
      rw [RH.CuspBridge.mem_integers_iff, mem_closedBall_zero_iff]
    rw [this]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  · change IsOpen (((⊤ : Subring (C.K (Place.infinite w))) : Set (C.K (Place.infinite w))))
    rw [Subring.coe_top]
    exact isOpen_univ

instance fact_isOpen_ring : Fact (∀ v, IsOpen (C.ring v : Set (C.K v))) := ⟨isOpen_ring C⟩

instance t2_mgl (n : ℕ) : T2Space (MGL n (Adeles C)) := by
  have : T2Space (Matrix (Fin n) (Fin n) (Adeles C)) :=
    inferInstanceAs (T2Space (Fin n → Fin n → Adeles C))
  exact Units.isEmbedding_embedProduct.t2Space

/-- **`F` is discrete in OpenAI's adeles** (from Alpöge's `discreteTopology_principalSubgroup` through B2). -/
theorem rational_discrete {n : ℕ} (A : Atlas C n) (hA : A.Sound) :
    ∃ U : Set (Adeles C), IsOpen U ∧ (0 : Adeles C) ∈ U ∧ ∀ x : F, A.diag x ∈ U → x = 0 := by
  have hd := GroundTheory.Global.discreteTopology_principalSubgroup F
  obtain ⟨V, hV, hV0⟩ : ∃ V : Set (Ad F), IsOpen V ∧
      (Subtype.val ⁻¹' V : Set (AdeleRing.principalSubgroup (𝓞 F) F)) = {0} :=
    isOpen_induced_iff.1 (isOpen_discrete ({0} : Set (AdeleRing.principalSubgroup (𝓞 F) F)))
  have memV : ∀ y : AdeleRing.principalSubgroup (𝓞 F) F, (y : Ad F) ∈ V ↔ y = 0 := fun y => by
    change y ∈ (Subtype.val ⁻¹' V : Set _) ↔ _
    rw [hV0]; rfl
  refine ⟨adeleEquiv C ⁻¹' V, hV.preimage (continuous_adeleEquiv C), ?_, fun x hx => ?_⟩
  · change adeleEquiv C 0 ∈ V
    rw [map_zero]
    exact (memV 0).2 rfl
  · change adeleEquiv C (A.diag x) ∈ V at hx
    rw [adeleEquiv_diag C A hA] at hx
    have h := (memV ⟨algebraMap F (Ad F) x, x, rfl⟩).1 hx
    have h' : algebraMap F (Ad F) x = 0 := congrArg Subtype.val h
    exact (AdeleRing.algebraMap_injective (𝓞 F) F) (h'.trans (map_zero _).symm)

variable {C}

/-- **`GL_n(F)` is discrete in `GL_n(Adeles C)`**: a neighbourhood of `1` meeting the rational points only in `1`. -/
theorem rational_range_nhd {n : ℕ} (A : Atlas C n) (hA : A.Sound) :
    ∃ W : Set (MGL n (Adeles C)), IsOpen W ∧ (1 : MGL n (Adeles C)) ∈ W ∧
      ∀ γ : MGL n F, A.rational γ ∈ W → γ = 1 := by
  obtain ⟨U, hU, h0, hx⟩ := rational_discrete C A hA
  refine ⟨⋂ i, ⋂ j, {g : MGL n (Adeles C) | g.val i j - (1 : Matrix (Fin n) (Fin n) (Adeles C)) i j ∈ U},
    isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hU.preimage (f := fun g : MGL n (Adeles C) => g.val i j - (1 : Matrix (Fin n) (Fin n) (Adeles C)) i j)
        ((Units.continuous_val.matrix_elem i j).sub continuous_const), ?_, fun γ hγ => ?_⟩
  · simp only [mem_iInter, mem_ofPred_eq, Units.val_one, sub_self]
    exact fun _ _ => h0
  · refine Matrix.GeneralLinearGroup.ext fun i j => ?_
    have h := mem_iInter.1 (mem_iInter.1 hγ i) j
    have e : (A.rational γ).val i j - (1 : Matrix (Fin n) (Fin n) (Adeles C)) i j =
        A.diag ((γ : Matrix (Fin n) (Fin n) F) i j - (1 : Matrix (Fin n) (Fin n) F) i j) := by
      rw [map_sub]
      congr 1
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    change _ ∈ U at h
    rw [e] at h
    have := hx _ h
    rw [sub_eq_zero] at this
    rw [this]
    rfl

end RH.CuspBridge.WeilTop

#print axioms RH.CuspBridge.WeilTop.adeleHomeo
#print axioms RH.CuspBridge.WeilTop.locallyCompact_adeles
#print axioms RH.CuspBridge.WeilTop.locallyCompact_mgl
#print axioms RH.CuspBridge.WeilTop.t2_mgl
#print axioms RH.CuspBridge.WeilTop.rational_discrete
#print axioms RH.CuspBridge.WeilTop.rational_range_nhd
