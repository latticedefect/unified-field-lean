import Vendor.Whole.Dec22.HartnollAdelic.HeckeDirichlet
import Vendor.Whole.Dec12.OpenaiErh.ERHDoors
import OAI.NumberTheory.Transcendence.Arith.Place.BaseField
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Instances.ZMod

/-!
# Every Dirichlet character is a finite-order Hecke character of ℚ

* `DirichletHecke.ideleEquiv`: OpenAI's place-indexed idèles `Idele K` and the units of Mathlib's adèle ring are
  isomorphic topological groups, by `HeckeDirichlet.ideleMap` and its inverse `DirichletHecke.ideleInv`, which takes
  the local inverses at every place (`ideleInv_ideleMap`, `ideleMap_ideleInv`, `continuous_ideleInv`).
* `DirichletHecke.rayChar N`: the ray class character mod `N∞` of `ℚ` on the place-indexed idèles, with values in
  `(ℤ/N)ˣ`. On idèles that are units at every prime it is `y ↦ sign(y_∞) · CRT(y_p mod p^{v_p(N)})_{p ∣ N}`
  (`DirichletHecke.ray`). It is extended by `Idele.extend`, since every idèle is a principal idèle times such a `y`
  (`Idele.clears_rat_empty`). It is continuous, trivial on `ℚˣ`, and sends the single at `q ∤ N` of a unit `x` of
  `ℚ_q` to `q^{−ord x}` (`rayChar_single`).
* `DirichletHecke.heckeChar N χ`: the Hecke character `x ↦ χ(rayChar(x))⁻¹` on Mathlib's idèles. At every prime
  `q ∤ N` it is unramified (`heckeChar_unramified`) and takes the value `χ(q)` at a uniformizer (`heckeChar_single`).
* `heckeOfDirichlet : RH.OpenAIERH.HeckeOfDirichlet`, and from it `dirichletCriticalLine_openai` and
  `generalizedRH_openai`.

`DirichletHecke.infQ` is OpenAI's `Idele.CycloRat.inf` (`Cyclo/Character.lean`, private there), restated word for word.
The properness argument in `isProperMap_finiteMap` is the one inside their `HeckeTransport.surjective_finiteMap`
(`LFunction/Hecke.lean`).

On the proof path: `heckeOfDirichlet` is the Dirichlet–Hecke correspondence over `ℚ`, the one open input of OpenAI's
route from their `dedekindZeta_criticalLine` to GRH for Dirichlet `L`-functions (`dirichletCriticalLine_of_nodes`).
With it, that route needs no hypothesis.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BilliardBound.DirichletHecke

open NumberField OAI.NumberTheory.Transcendence Arith Filter Topology
open RH.BilliardBound.HeckeDirichlet

variable {K : Type} [Field K] [NumberField K]

section Inverse

variable (v : FinPlace K)

/-- `finiteMap` is proper: the norms on the two sides differ by the power `deg v`. -/
lemma isProperMap_finiteMap : IsProperMap (finiteMap v) := by
  apply isProperMap_of_comp_of_t2 (continuous_finiteMap v)
    (continuous_norm.rpow_const (p := (v.deg : ℝ)⁻¹) (fun _ => .inr (by positivity)))
  convert isProperMap_dist (0 : v.place.Completion) using 1
  ext x
  rw [Function.comp_apply, norm_finiteMap, dist_zero_left,
    Real.pow_rpow_inv_natCast (norm_nonneg _) v.deg_pos.ne']

/-- `finiteMap` as a ring isomorphism. -/
def finiteEquiv : v.place.Completion ≃+* v.adicCompletion K :=
  RingEquiv.ofBijective (finiteMap v) ⟨(finiteMap v).injective, surjective_finiteMap v⟩

lemma finiteEquiv_apply (x : v.place.Completion) : finiteEquiv v x = finiteMap v x := rfl

lemma continuous_finiteEquiv_symm : Continuous (finiteEquiv v).symm :=
  ((finiteEquiv v).toEquiv.toHomeomorphOfContinuousClosed (continuous_finiteMap v)
    (isProperMap_finiteMap v).isClosedMap).symm.continuous

lemma norm_finiteEquiv_symm_le_one {a : v.adicCompletion K} (ha : a ∈ v.adicCompletionIntegers K) :
    ‖(finiteEquiv v).symm a‖ ≤ 1 := by
  have h : finiteMap v ((finiteEquiv v).symm a) = a := (finiteEquiv v).apply_symm_apply a
  rw [v.mem_adicCompletionIntegers _ K] at ha
  rw [← Valued.toNormedField.norm_le_one_iff, ← h, norm_finiteMap] at ha
  exact (pow_le_one_iff_of_nonneg (norm_nonneg _) v.deg_pos.ne').mp ha

lemma continuous_infiniteMap_symm (w : InfinitePlace K) : Continuous (infiniteMap w).symm :=
  (show Isometry (infiniteMap w).symm from Isometry.of_dist_eq fun _ _ => rfl).continuous

/-- Mathlib's adèle ring at an infinite place. -/
def infEval (w : InfinitePlace K) : AdeleRing (𝓞 K) K →+* w.Completion :=
  (Pi.evalRingHom _ w).comp (RingHom.fst (InfiniteAdeleRing K) (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K))

/-- Mathlib's adèle ring at a finite place. -/
def finEval : AdeleRing (𝓞 K) K →+* v.adicCompletion K :=
  (RestrictedProduct.evalRingHom _ v).comp
    (RingHom.snd (InfiniteAdeleRing K) (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K))

lemma continuous_infEval (w : InfinitePlace K) : Continuous (infEval (K := K) w) :=
  (continuous_apply w).comp continuous_fst

lemma continuous_finEval : Continuous (finEval v) :=
  (RestrictedProduct.continuous_eval v).comp continuous_snd

/-- The place-indexed local components of a unit of Mathlib's adèle ring. -/
def localInv (x : (AdeleRing (𝓞 K) K)ˣ) : (w : Place K) → w.Completionˣ
  | .inf w => Units.map (infiniteMap w).symm.toRingHom.toMonoidHom
      (Units.map (infEval w).toMonoidHom x)
  | .fin v => Units.map (finiteEquiv v).symm.toRingHom.toMonoidHom
      (Units.map (finEval v).toMonoidHom x)

lemma localInv_mem (x : (AdeleRing (𝓞 K) K)ˣ) (h1 : finEval v x ∈ v.adicCompletionIntegers K)
    (h2 : finEval v ↑x⁻¹ ∈ v.adicCompletionIntegers K) : localInv x (.fin v) ∈ (Place.fin v).subgroup := by
  rw [Place.mem_subgroup_subring, Place.mem_subring_fin, Place.mem_subring_fin]
  exact ⟨norm_finiteEquiv_symm_le_one v h1, norm_finiteEquiv_symm_le_one v h2⟩

lemma eventually_localInv_mem (x : (AdeleRing (𝓞 K) K)ˣ) :
    ∀ᶠ w in cofinite, localInv x w ∈ w.subgroup := by
  rw [Place.eventually_iff_fin]
  filter_upwards [(x : AdeleRing (𝓞 K) K).2.2, (↑x⁻¹ : AdeleRing (𝓞 K) K).2.2] with v h1 h2
  exact localInv_mem v x h1 h2

/-- The inverse of `ideleMap`: a unit of Mathlib's adèle ring as a place-indexed idèle. -/
def ideleInv : (AdeleRing (𝓞 K) K)ˣ →* Idele K where
  toFun x := ⟨localInv x, eventually_localInv_mem x⟩
  map_one' := Idele.ext fun w => by cases w <;> simp [localInv]
  map_mul' x y := Idele.ext fun w => by
    change localInv (x * y) w = localInv x w * localInv y w
    cases w <;> simp [localInv]

lemma ideleInv_apply (x : (AdeleRing (𝓞 K) K)ˣ) (w : Place K) : ideleInv x w = localInv x w := rfl

lemma continuous_localInv (w : Place K) :
    Continuous fun x : (AdeleRing (𝓞 K) K)ˣ => localInv x w := by
  cases w with
  | inf w =>
    have h1 : Continuous (Units.map (infEval (K := K) w).toMonoidHom) :=
      Units.continuous_map (continuous_infEval w)
    have h2 : Continuous (Units.map (infiniteMap w).symm.toRingHom.toMonoidHom) :=
      Units.continuous_map (continuous_infiniteMap_symm w)
    exact h2.comp h1
  | fin v =>
    have h1 : Continuous (Units.map (finEval v).toMonoidHom) :=
      Units.continuous_map (continuous_finEval v)
    have h2 : Continuous (Units.map (finiteEquiv v).symm.toRingHom.toMonoidHom) :=
      Units.continuous_map (continuous_finiteEquiv_symm v)
    exact h2.comp h1

lemma continuous_ideleInv : Continuous (ideleInv (K := K)) := by
  refine continuous_iff_continuousAt.mpr fun x => Idele.tendsto_iff.mpr
    ⟨fun w => (continuous_localInv w).tendsto x, ?_⟩
  have hO : ∀ v : FinPlace K, IsOpen (v.adicCompletionIntegers K : Set (v.adicCompletion K)) :=
    fun _ => Valued.isOpen_valuationSubring _
  let P : FinPlace K → Prop := fun v =>
    finEval v x ∈ v.adicCompletionIntegers K ∧ finEval v ↑x⁻¹ ∈ v.adicCompletionIntegers K
  let U : Set (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K) :=
    {f | ∀ v, P v → f v ∈ v.adicCompletionIntegers K}
  have hU : IsOpen U := RestrictedProduct.isOpen_forall_imp_mem hO
  have c1 : Continuous fun a : (AdeleRing (𝓞 K) K)ˣ => (a : AdeleRing (𝓞 K) K).2 :=
    continuous_snd.comp Units.continuous_val
  have c2 : Continuous fun a : (AdeleRing (𝓞 K) K)ˣ => (↑a⁻¹ : AdeleRing (𝓞 K) K).2 :=
    c1.comp continuous_inv
  refine ⟨{w | ∀ v, w = Place.fin v → P v}, ?_, ?_⟩
  · change ∀ᶠ w in cofinite, ∀ v, w = Place.fin v → P v
    rw [Place.eventually_iff_fin]
    filter_upwards [(x : AdeleRing (𝓞 K) K).2.2, (↑x⁻¹ : AdeleRing (𝓞 K) K).2.2] with v h1 h2
    intro v' hv
    injection hv with hv
    subst hv
    exact ⟨h1, h2⟩
  · filter_upwards [(hU.preimage c1).mem_nhds (fun v hv => hv.1),
      (hU.preimage c2).mem_nhds (fun v hv => hv.2)] with a ha ha' w hw
    cases w with
    | inf w => simp
    | fin v => exact localInv_mem v a (ha v (hw v rfl)) (ha' v (hw v rfl))

/-- `ideleInv` is a left inverse of `ideleMap`. -/
lemma ideleInv_ideleMap (y : Idele K) : ideleInv (ideleMap y) = y := by
  refine Idele.ext fun w => ?_
  cases w with
  | inf w =>
    apply Units.ext
    exact (infiniteMap w).symm_apply_apply (y (.inf w) : (Place.inf w).Completion)
  | fin v =>
    apply Units.ext
    exact (finiteEquiv v).symm_apply_apply (y (.fin v) : (Place.fin v).Completion)

/-- `ideleInv` is a right inverse of `ideleMap`. -/
lemma ideleMap_ideleInv (x : (AdeleRing (𝓞 K) K)ˣ) : ideleMap (ideleInv x) = x := by
  apply Units.ext
  refine Prod.ext (funext fun w => ?_) (IsDedekindDomain.FiniteAdeleRing.ext K fun v => ?_)
  · exact (infiniteMap w).apply_symm_apply (infEval w x)
  · exact (finiteEquiv v).apply_symm_apply (finEval v x)

/-- The place-indexed idèles are Mathlib's idèles: `ideleMap` is an isomorphism of topological groups. -/
def ideleEquiv : Idele K ≃ₜ* (AdeleRing (𝓞 K) K)ˣ where
  toFun := ideleMap
  invFun := ideleInv
  left_inv := ideleInv_ideleMap
  right_inv := ideleMap_ideleInv
  map_mul' := map_mul ideleMap
  continuous_toFun := continuous_ideleMap
  continuous_invFun := continuous_ideleInv

end Inverse

/-! ## The ray class character mod `N` on the place-indexed idèles of `ℚ` -/

section Padic

variable {p : ℕ} [Fact p.Prime]

lemma continuous_toZModPow (e : ℕ) : Continuous (PadicInt.toZModPow (p := p) e) := by
  refine continuous_discrete_rng.mpr fun b => isOpen_iff_mem_nhds.mpr fun a ha => ?_
  have hr : (0 : ℝ) < (p : ℝ) ^ (-(e : ℤ)) := zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds a hr) fun x hx => ?_
  have h : x - a ∈ RingHom.ker (PadicInt.toZModPow (p := p) e) := by
    rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow]
    rwa [Metric.mem_closedBall, dist_eq_norm] at hx
  rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h
  rw [Set.mem_preimage, Set.mem_singleton_iff, h]
  exact ha

variable (v : PPlace ℚ p)

/-- A norm-one unit at a place `v` of `ℚ` over `p`, as a `p`-adic integer. -/
def locInt : v.place.subgroup →* ℤ_[p] where
  toFun u := ⟨v.ratEquiv ((u : v.place.Completionˣ) : v.place.Completion), by
    rw [v.norm_ratEquiv]
    exact ((Place.mem_subgroup_fin v.val _).mp u.2).le⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := by
    apply Subtype.ext
    change v.ratEquiv (((a * b : v.place.subgroup) : v.place.Completionˣ) : v.place.Completion) =
      v.ratEquiv ((a : v.place.Completionˣ) : v.place.Completion) *
        v.ratEquiv ((b : v.place.Completionˣ) : v.place.Completion)
    rw [Subgroup.coe_mul, Units.val_mul, map_mul]

lemma continuous_locInt : Continuous (locInt v) :=
  (v.isometry_ratEquiv.continuous.comp (Units.continuous_val.comp continuous_subtype_val)).subtype_mk _

/-- A norm-one unit at a place `v` of `ℚ` over `p`, reduced mod `p ^ e`. -/
def locRed (e : ℕ) : v.place.subgroup →* (ZMod (p ^ e))ˣ :=
  ((PadicInt.toZModPow e).toMonoidHom.comp (locInt v)).toHomUnits

lemma continuous_locRed (e : ℕ) : Continuous (locRed v e) := by
  have h : Continuous ((PadicInt.toZModPow e).toMonoidHom.comp (locInt v)) :=
    (continuous_toZModPow e).comp (continuous_locInt v)
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  have e' : (fun u => ((locRed v e u)⁻¹ : (ZMod (p ^ e))ˣ).val) =
      (PadicInt.toZModPow e).toMonoidHom.comp (locInt v) ∘ fun u => u⁻¹ := by
    funext u
    rw [← map_inv]
    rfl
  rw [e']
  exact h.comp continuous_inv

lemma locRed_intCast (e : ℕ) (u : v.place.subgroup) (m : ℤ)
    (hu : ((u : v.place.Completionˣ) : v.place.Completion) = algebraMap ℚ _ (m : ℚ)) :
    ((locRed v e u : (ZMod (p ^ e))ˣ) : ZMod (p ^ e)) = m := by
  have h : locInt v u = (m : ℤ_[p]) := by
    apply Subtype.ext
    change v.ratEquiv ((u : v.place.Completionˣ) : v.place.Completion) = ((m : ℤ_[p]) : ℚ_[p])
    rw [hu, v.ratEquiv_algebraMap]
    push_cast
    rfl
  change PadicInt.toZModPow e (locInt v u) = m
  rw [h, map_intCast]

/-- Evaluation of a unit-everywhere idèle at a place `v` over `p`. -/
def evalSub : Idele.restricted ℚ ∅ →* v.place.subgroup :=
  ((Idele.eval v.place).comp (Idele.restricted ℚ ∅).subtype).codRestrict _ fun y =>
    Idele.mem_level.mp y.2 v.place (by simp [PPlace.place])

omit [Fact p.Prime] in
lemma continuous_evalSub : Continuous (evalSub v) :=
  ((Idele.continuous_eval _).comp continuous_subtype_val).subtype_mk _

end Padic

section Ray

variable (N : ℕ) [NeZero N]

/-- A prime factor of `N` is prime. -/
local instance factPrime (p : N.primeFactors) : Fact (p : ℕ).Prime :=
  ⟨Nat.prime_of_mem_primeFactors p.2⟩

/-- The Chinese remainder theorem on units: `∏_{p ∣ N} (ℤ/p^{v_p(N)})ˣ ≃ (ℤ/N)ˣ`. -/
def crt : (Π p : N.primeFactors, (ZMod ((p : ℕ) ^ N.factorization p))ˣ) ≃* (ZMod N)ˣ :=
  MulEquiv.piUnits.symm.trans (Units.mapEquiv (ZMod.equivPi N (NeZero.ne N)).symm.toMulEquiv)

/-- Reduction of a unit mod `N` to the prime powers dividing `N`. -/
def toPi : (ZMod N)ˣ →* Π p : N.primeFactors, (ZMod ((p : ℕ) ^ N.factorization p))ˣ :=
  MonoidHom.pi fun p => Units.map (ZMod.castHom (Nat.ordProj_dvd N p) _).toMonoidHom

lemma crt_toPi (u : (ZMod N)ˣ) : crt N (toPi N u) = u := by
  refine (MulEquiv.eq_symm_apply (crt N)).mp ?_
  funext p
  apply Units.ext
  change ZMod.castHom (Nat.ordProj_dvd N p) _ (u : ZMod N) = (ZMod.equivPi N (NeZero.ne N) u) p
  exact RingHom.congr_fun (Subsingleton.elim _
    ((Pi.evalRingHom _ p).comp (ZMod.equivPi N (NeZero.ne N)).toRingHom)) _

/-- The infinite place of `ℚ`. -/
def infQ : InfinitePlace ℚ := Classical.ofNonempty

/-- The sign at infinity of a unit-everywhere idèle. -/
def sgnZ : Idele.restricted ℚ ∅ →* ℤˣ :=
  (Place.Infinity.sign infQ).comp ((Idele.eval (.inf infQ)).comp (Idele.restricted ℚ ∅).subtype)

lemma continuous_sgnZ : Continuous sgnZ :=
  (Place.Infinity.continuous_sign _).comp ((Idele.continuous_eval _).comp continuous_subtype_val)

/-- The components at the primes dividing `N`, each reduced mod `p ^ {v_p(N)}`. -/
def redPi : Idele.restricted ℚ ∅ →* Π p : N.primeFactors, (ZMod ((p : ℕ) ^ N.factorization p))ˣ :=
  MonoidHom.pi fun p => (locRed (Classical.ofNonempty : PPlace ℚ p) _).comp (evalSub _)

omit [NeZero N] in
lemma continuous_redPi : Continuous (redPi N) :=
  continuous_pi fun _ => (continuous_locRed _ _).comp (continuous_evalSub _)

/-- The ray class map mod `N∞` on unit-everywhere idèles: `y ↦ sign(y_∞) · (y_p mod p^{v_p(N)})_{p ∣ N}`. -/
def ray : Idele.restricted ℚ ∅ →* (ZMod N)ˣ :=
  ((Units.map (Int.castRingHom (ZMod N)).toMonoidHom).coprod (crt N).toMonoidHom).comp
    (sgnZ.prod (redPi N))

lemma continuous_ray : Continuous (ray N) := by
  have h : Continuous ((Units.map (Int.castRingHom (ZMod N)).toMonoidHom).coprod
      (crt N).toMonoidHom) := continuous_of_discreteTopology
  exact h.comp (continuous_sgnZ.prodMk (continuous_redPi N))

lemma isReal_infQ : infQ.IsReal :=
  ⟨infQ.embedding, ComplexEmbedding.isReal_iff.mpr (Subsingleton.elim _ _), infQ.mk_embedding⟩

/-- Principal unit-everywhere idèles are `±1`, and `ray` is trivial on both. -/
lemma ray_diag (a : ℚˣ) (ha : Idele.diag a ∈ Idele.restricted ℚ ∅) : ray N ⟨Idele.diag a, ha⟩ = 1 := by
  rcases Idele.pm_of_diag_restricted_rat ha with rfl | rfl
  · have h1 : (⟨Idele.diag 1, ha⟩ : Idele.restricted ℚ ∅) = 1 := Subtype.ext (map_one _)
    rw [h1, map_one]
  · have hs : sgnZ ⟨Idele.diag (-1), ha⟩ = -1 := by
      have hm : Idele.diag (-1 : ℚˣ) (.inf infQ) = -1 := by ext; simp
      change Place.Infinity.sign infQ (Idele.diag (-1 : ℚˣ) (.inf infQ)) = -1
      rw [hm, Place.Infinity.sign_neg_one isReal_infQ]
    have hr : redPi N ⟨Idele.diag (-1), ha⟩ = toPi N (-1) := by
      funext q
      apply Units.ext
      change Units.val (locRed (Classical.ofNonempty : PPlace ℚ q) (N.factorization q)
          (evalSub _ ⟨Idele.diag (-1), ha⟩)) =
        ZMod.castHom (Nat.ordProj_dvd N q) _ ((-1 : (ZMod N)ˣ) : ZMod N)
      rw [locRed_intCast _ _ _ (-1) ((Idele.diag_apply_val _ _).trans (by simp)), Units.val_neg,
        Units.val_one, map_neg, map_one, Int.cast_neg, Int.cast_one]
    change Units.map (Int.castRingHom (ZMod N)).toMonoidHom (sgnZ _) * crt N (redPi N _) = 1
    rw [hs, hr, crt_toPi]
    ext
    simp

/-- The ray class character mod `N∞` of `ℚ` on the place-indexed idèles: `ray` extended by triviality on the
principal idèles. -/
def rayChar : Idele ℚ →* (ZMod N)ˣ :=
  Idele.extend Idele.clears_rat_empty.clearsPow (ray N) (ray_diag N)

lemma rayChar_restricted (y : Idele.restricted ℚ ∅) : rayChar N y = ray N y := by
  rw [rayChar, Idele.extend_apply, pow_one]

lemma rayChar_diag (a : ℚˣ) : rayChar N (Idele.diag a) = 1 :=
  Idele.extend_diag _ _ _ a

lemma continuous_rayChar : Continuous (rayChar N) :=
  Idele.continuous_extend _ _ _ (continuous_ray N)

lemma sign_base (v : FinPlace ℚ) :
    Place.Infinity.sign infQ (Idele.diag (Idele.CycloRat.base v) (.inf infQ)) = 1 := by
  rw [Place.Infinity.sign_eq_one_iff]
  intro hv
  rw [Idele.diag_apply_val, Idele.CycloRat.base, Units.val_mk0, map_natCast, map_natCast]
  exact_mod_cast v.resPrime.property.pos

/-- At a prime `q` prime to `N`, `rayChar` sends the single of a unit `x` of `ℚ_q` to `q ^ (−ord x)`. -/
lemma rayChar_single (v : FinPlace ℚ) (hv : (v.resPrime : ℕ).Coprime N) (x : v.place.Completionˣ) :
    rayChar N (Idele.single v.place x) = (ZMod.unitOfCoprime _ hv) ^ (-v.ord x) := by
  set b := Idele.CycloRat.base v
  set n := v.ord x
  have hy := Idele.CycloRat.unitized v x
  have e : Idele.single v.place x =
      (Idele.single v.place x / Idele.diag (b ^ n)) * Idele.diag (b ^ n) := (div_mul_cancel _ _).symm
  rw [e, map_mul, rayChar_diag, mul_one]
  change rayChar N ((⟨_, hy⟩ : Idele.restricted ℚ ∅) : Idele ℚ) = _
  rw [rayChar_restricted]
  have hs : sgnZ ⟨_, hy⟩ = 1 := by
    change Place.Infinity.sign infQ ((Idele.single v.place x / Idele.diag (b ^ n)) (.inf infQ)) = 1
    rw [RestrictedProduct.div_apply, Idele.single_ne (by simp), map_zpow, Idele.zpow_apply, map_div,
      map_one, map_zpow, sign_base, one_zpow, div_one]
  have hr : redPi N ⟨_, hy⟩ = toPi N (ZMod.unitOfCoprime _ hv ^ (-n)) := by
    funext q
    set w : PPlace ℚ q := Classical.ofNonempty
    have hne : w.val ≠ v := by
      intro h
      have h1 : (v.resPrime : ℕ) = q := h ▸ w.property
      have h2 : (q : ℕ) ∣ N := Nat.dvd_of_mem_primeFactors q.2
      rw [← h1] at h2
      exact v.resPrime.property.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hv h2)
    have hne' : w.place ≠ v.place := fun h => hne (Place.fin.inj h)
    let ub : w.place.subgroup :=
      ⟨Idele.diag b w.place, (Place.mem_subgroup_fin _ _).mpr (Idele.CycloRat.normDiag_ne v w.val hne)⟩
    have hev : evalSub w ⟨_, hy⟩ = ub ^ (-n) := by
      apply Subtype.ext
      rw [Subgroup.coe_zpow]
      change (Idele.single v.place x / Idele.diag (b ^ n)) w.place = (Idele.diag b w.place) ^ (-n)
      rw [RestrictedProduct.div_apply, Idele.single_ne hne', map_zpow, Idele.zpow_apply, one_div,
        zpow_neg]
    change locRed w (N.factorization q) (evalSub w ⟨_, hy⟩) =
      Units.map (ZMod.castHom (Nat.ordProj_dvd N q) _).toMonoidHom (ZMod.unitOfCoprime _ hv ^ (-n))
    rw [hev, map_zpow, map_zpow]
    congr 1
    apply Units.ext
    rw [locRed_intCast w _ ub (v.resPrime : ℕ) ((Idele.diag_apply_val _ _).trans (by simp [b, Idele.CycloRat.base]))]
    simp
  change Units.map (Int.castRingHom (ZMod N)).toMonoidHom (sgnZ _) * crt N (redPi N _) = _
  rw [hs, hr, crt_toPi, map_one, one_mul]

end Ray

/-! ## The Hecke character of a Dirichlet character -/

section Hecke

open RH.OpenAIERH (HeckeCharacter IsUnramifiedAt ideleSingle)

variable (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N)

/-- The Hecke character of `χ` on the place-indexed idèles: `x ↦ χ(rayChar(x)⁻¹)`. -/
def heckeQ : Idele ℚ →* ℂ :=
  ((Units.coeHom ℂ).comp χ.toUnitHom).comp (rayChar N)⁻¹

lemma heckeQ_apply (x : Idele ℚ) : heckeQ N χ x = χ ((rayChar N x)⁻¹ : (ZMod N)ˣ) := by
  simp [heckeQ]

lemma continuous_heckeQ : Continuous (heckeQ N χ) := by
  have h : Continuous fun u : (ZMod N)ˣ => χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := continuous_of_discreteTopology
  have e : ⇑(heckeQ N χ) = (fun u : (ZMod N)ˣ => χ ((u⁻¹ : (ZMod N)ˣ) : ZMod N)) ∘ rayChar N :=
    funext (heckeQ_apply N χ)
  rw [e]
  exact h.comp (continuous_rayChar N)

/-- The Hecke character of `χ` on Mathlib's idèles of `ℚ`: `heckeQ` composed with `ideleInv`. -/
def heckeChar : HeckeCharacter ℚ where
  character := ⟨(heckeQ N χ).comp ideleInv, (continuous_heckeQ N χ).comp continuous_ideleInv⟩
  principal x := by
    change heckeQ N χ (ideleInv (Units.map (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ)).toMonoidHom x)) = 1
    rw [← ideleMap_diag, ideleInv_ideleMap, heckeQ_apply, rayChar_diag, inv_one, Units.val_one,
      map_one]
  finite_order := ⟨Fintype.card (ZMod N)ˣ, Fintype.card_pos, fun x => by
    change heckeQ N χ (ideleInv x) ^ _ = 1
    rw [heckeQ_apply, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]⟩

lemma heckeChar_single (v : FinPlace ℚ) (hv : (v.resPrime : ℕ).Coprime N) (y : v.place.Completionˣ) :
    (heckeChar N χ).character (ideleSingle v (localUnits v y)) =
      χ ((ZMod.unitOfCoprime _ hv ^ v.ord y : (ZMod N)ˣ) : ZMod N) := by
  change heckeQ N χ (ideleInv (ideleSingle v (localUnits v y))) = _
  rw [← ideleMap_single, ideleInv_ideleMap, heckeQ_apply, rayChar_single N v hv, ← zpow_neg, neg_neg]

lemma heckeChar_unramified (v : FinPlace ℚ) (hv : (v.resPrime : ℕ).Coprime N) :
    IsUnramifiedAt (heckeChar N χ) v := by
  intro x hx
  obtain ⟨y, rfl⟩ := surjective_localUnits v x
  have hy : v.ord y = 0 :=
    (valuation_finiteMap_iff v y 0).mp (by rw [neg_zero, WithZero.exp_zero]; exact hx)
  rw [heckeChar_single N χ v hv, hy, zpow_zero, Units.val_one, map_one]

end Hecke

end RH.BilliardBound.DirichletHecke

namespace RH.BilliardBound

open OAI.NumberTheory.Transcendence.Arith RH.BilliardBound.HeckeDirichlet RH.BilliardBound.DirichletHecke

/-- **The Dirichlet–Hecke correspondence over `ℚ`**: for every modulus `N ≠ 0` and Dirichlet character `χ` mod `N`
there is a finite-order idèle-class character `ψ` of `ℚ` whose Euler denominators are `1 − χ(p) p^{−s}` at every prime
`v = (p)` with `p` prime to `N`. On the proof path: it is the one open input of OpenAI's route from their
`dedekindZeta_criticalLine` to GRH for Dirichlet `L`-functions (`dirichletCriticalLine_of_nodes`); with it that route
needs no hypothesis. -/
theorem heckeOfDirichlet : RH.OpenAIERH.HeckeOfDirichlet := by
  intro N _ χ
  refine ⟨heckeChar N χ, fun D hD (v : FinPlace ℚ) s hv => ?_⟩
  have hn : Ideal.absNorm v.asIdeal = (v.resPrime : ℕ) := Idele.CycloRat.absNorm v
  have hc : (v.resPrime : ℕ).Coprime N := (ZMod.isUnit_iff_coprime _ N).mp (by rwa [hn] at hv)
  obtain ⟨x, hx⟩ := hD.exists_uniformizer v
  obtain ⟨y, rfl⟩ := surjective_localUnits v x
  have hy : v.ord y = 1 := (valuation_finiteMap_iff v y 1).mp hx
  rw [hD.formula v _ hx s, if_pos (heckeChar_unramified N χ v hc), heckeChar_single N χ v hc, hy, zpow_one,
    ZMod.coe_unitOfCoprime, hn]

/-- Every zero of a Dirichlet `L`-function in the open critical strip has real part `1/2`: OpenAI's route
`dirichletCriticalLine_of_nodes` applied to `heckeOfDirichlet`. On the proof path: it is that route's conclusion with
its open input closed. -/
theorem dirichletCriticalLine_openai : RH.OpenAIERH.DirichletCriticalLine :=
  RH.OpenAIERH.dirichletCriticalLine_of_nodes heckeOfDirichlet

/-- GRH for Dirichlet `L`-functions right of `1/2`: for `χ` mod `N ≠ 0` and `Re s > 1/2`, `L(χ, s) ≠ 0` unless `χ = 1`
and `s = 1`, by OpenAI's route `generalizedRH_of_nodes` applied to `heckeOfDirichlet`. On the proof path: it is the GRH
root's statement through that route. -/
theorem generalizedRH_openai : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0 :=
  RH.OpenAIERH.generalizedRH_of_nodes heckeOfDirichlet

end RH.BilliardBound
