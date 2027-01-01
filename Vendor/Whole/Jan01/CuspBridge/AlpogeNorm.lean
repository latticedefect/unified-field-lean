import Vendor.Whole.Jan01.CuspBridge.WeilSpace
import GroundTheory.AutomorphicForms.Reduction
import GroundTheory.AutomorphicForms.CuspidalDiscreteness.Unimodular

/-!
# The cusp bridge: OpenAI's idèle norm is Alpöge's `detModule`

Tom, 2027-01-01: "we have it, build it, connect it". The irreducibility proof (`IrredCusp.lean`, `GPS.lean`) works on Alpöge's model
of the automorphic quotient: `normOneGL K n` (the `g ∈ GL_n(𝔸_K)` with `|det g|_𝔸 = 1`, through `detModule K n`, the idèle
module `∏_w ‖x_w‖^{m_w} · ∏ᶠ_v ‖x_v‖` of the determinant) and `rationalGLOne K n` (`GL_n(K)` inside it).

Proved here, for every number field `F`, `C : Completions F`, `A : Atlas C n` with `A.Sound`, with no hypothesis:
* **`norm_eq_detModule`**: `A.norm g = detModule F n (glEquiv C n g)` for every `g` (OpenAI's `∏ᶠ_v ‖det g_v‖^{degree v}`
  against Alpöge's module; place by place through `finEquiv` with `‖y‖^{degree v} = ‖finEquiv y‖` (`localNorm_fin`, from
  `norm_finEquiv` and `expo_mul_degree`) and through `infEquiv` with `degree w = mult w` (`localNorm_inf`)).
* `mem_G1_iff`: `g ∈ WeilSpace.G1 A hA ↔ glEquiv C n g ∈ normOneGL F n`.
* `glEquiv_rational_eq_diagonal`: OpenAI's rational points are Alpöge's `AdelicGLn.diagonal`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CuspBridge.AlpogeNorm

open NumberField IsDedekindDomain Filter Topology Set
open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.IdeleGroup
open scoped NumberField.AdeleRing

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ}

lemma det_glEquiv (g : MGL n (Adeles C)) :
    ((AdelicGLn.det F n (glEquiv C n g) : 𝔸[F])) = adeleEquiv C g.val.det := by
  rw [AdelicGLn.coe_det]
  change ((adeleEquiv C).toRingHom.mapMatrix g.val).det = _
  rw [← RingHom.map_det]
  rfl

lemma eval_det (g : MGL n (Adeles C)) (v : Place F) :
    g.val.det v = (Atlas.projectMatrix C v g).val.det := by
  change RestrictedProduct.evalRingHom (fun v : Place F => C.K v) v g.val.det = _
  rw [RingHom.map_det]
  rfl

lemma det_snd (g : MGL n (Adeles C)) (v : FinPlace F) :
    ((AdelicGLn.det F n (glEquiv C n g) : 𝔸[F])).2 v =
      finEquiv C v (Atlas.projectMatrix C (Place.finite v) g).val.det := by
  rw [det_glEquiv, ← eval_det]
  rfl

lemma det_fst (g : MGL n (Adeles C)) (w : InfinitePlace F) :
    ((AdelicGLn.det F n (glEquiv C n g) : 𝔸[F])).1 w =
      infEquiv C w (Atlas.projectMatrix C (Place.infinite w) g).val.det := by
  rw [det_glEquiv, ← eval_det]
  rfl

variable (A : Atlas C n) (hA : A.Sound)
include hA

lemma localNorm_fin (v : FinPlace F) (M : MGL n (C.K (Place.finite v))) :
    A.localNorm (Place.finite v) M = ‖finEquiv C v M.val.det‖ := by
  rw [Atlas.localNorm, norm_finEquiv C v, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
    expo_mul_degree A hA v, Real.rpow_one]

lemma localNorm_inf (w : InfinitePlace F) (M : MGL n (C.K (Place.infinite w))) :
    A.localNorm (Place.infinite w) M = ‖infEquiv C w M.val.det‖ ^ w.mult := by
  rw [Atlas.localNorm, norm_infEquiv, degree_eq_mult A hA w]

/-- **OpenAI's idèle norm is Alpöge's `detModule`.** -/
theorem norm_eq_detModule (g : MGL n (Adeles C)) : A.norm g = (detModule F n (glEquiv C n g) : ℝ) := by
  rw [(hA.total g).2, RH.CuspBridge.finprod_place _ (hA.total g).1]
  change _ = infiniteModule (AdelicGLn.det F n (glEquiv C n g)) * finiteModule (AdelicGLn.det F n (glEquiv C n g))
  rw [mul_comm]
  congr 1
  · unfold infiniteModule
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [localNorm_inf A hA, det_fst]
  · unfold finiteModule
    refine finprod_congr fun v => ?_
    rw [localNorm_fin A hA, det_snd]

/-- `G¹` is Alpöge's `normOneGL`. -/
theorem mem_G1_iff (g : MGL n (Adeles C)) : g ∈ WeilSpace.G1 A hA ↔ glEquiv C n g ∈ normOneGL F n := by
  rw [WeilSpace.mem_G1, mem_normOneGL, norm_eq_detModule A hA]
  rfl

/-- OpenAI's rational points are Alpöge's. -/
theorem glEquiv_rational_eq_diagonal (γ : MGL n F) : glEquiv C n (A.rational γ) = AdelicGLn.diagonal F n γ := by
  rw [glEquiv_rational C A hA γ]
  rfl

end RH.CuspBridge.AlpogeNorm

#print axioms RH.CuspBridge.AlpogeNorm.norm_eq_detModule
#print axioms RH.CuspBridge.AlpogeNorm.mem_G1_iff
#print axioms RH.CuspBridge.AlpogeNorm.glEquiv_rational_eq_diagonal
