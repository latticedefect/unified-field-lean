import Vendor.Whole.Dec22.HartnollAdelic.WaveNoTwist
import Vendor.Whole.Dec12.OpenaiErh.ERHDefs
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas
import OAI.NumberTheory.Transcendence.Arith.Cyclo.Rat
import OAI.NumberTheory.Transcendence.Arith.Place.Padic
import OAI.NumberTheory.Transcendence.Arith.Adele.Ray

/-!
# Every finite-order Hecke character of ℚ comes from a Dirichlet character

`RH.OpenAIERH.HeckeCharacter ℚ` is OpenAI's finite-order idèle-class character of `ℚ`: a continuous homomorphism
from the idèles `(𝔸_ℚ)ˣ` to `ℂ`, trivial on `ℚˣ`, of finite order.

* `dirichlet_of_hecke`: for every such `ψ` there are a modulus `N ≠ 0` and a Dirichlet character `χ` mod `N` such
  that at every prime `v` of `ℚ` with `N(v)` prime to `N`, `ψ` is unramified at `v` and `ψ(ϖ) = χ(N(v))` at every
  uniformizer `ϖ` of `ℚ_v`.
* `HeckeWave.no_hecke_character`: for an odd Hecke wave, no such `η` and real `t` give
  `λ_{N(v)}/√N(v) = η(ϖ)N(v)^{it} + η(ϖ)⁻¹N(v)^{−it}` at every unramified `v` and uniformizer `ϖ`.

The proof pulls `ψ` back along `HeckeDirichlet.ideleMap`, the continuous map from the place-indexed idèles
`OAI.NumberTheory.Transcendence.Arith.Idele ℚ` to the units of Mathlib's adèle ring. There its kernel is open
(`HeckeDirichlet.isOpen_ker_phi`) and every idèle is the product of its local components (`Idele.hasProd_single`).
So `ψ` is trivial on the local units at all but finitely many primes (`Idele.eventually_single_le`), trivial on the
positive integers at `∞` (`HeckeDirichlet.phi_inf_nat`), and at each remaining prime `p` constant on integers in one
class mod `p^k` (`HeckeDirichlet.exists_pow`). `χ(a)` is the inverse of the product of the local values of `a` at
those primes, and the principal idèle of a prime `q` gives `ψ(ϖ_q) = χ(q)` (`HeckeDirichlet.exists_dirichlet`).

On the proof path: `dirichlet_of_hecke` is the converse of the record's node `RH.OpenAIERH.HeckeOfDirichlet`, the
Dirichlet–Hecke correspondence over `ℚ`. Hartnoll–Yang's eq. 117 asks for a global adelic character gluing the wave's
local characters; `HeckeWave.no_hecke_character` says no finite-order idèle-class character of `ℚ` twisted by
`|·|^{it}` does.
-/

set_option autoImplicit false

noncomputable section

namespace RH.BilliardBound.HeckeDirichlet

open NumberField OAI.NumberTheory.Transcendence Arith Filter
open OAI.NumberTheory.ExtendedRiemannHypothesis (HeckeCharacter ideleSingle)

variable {K : Type} [Field K] [NumberField K]

/-! ## The place-indexed idèles in Mathlib's adèle ring -/

section Finite
variable (v : FinPlace K)

/-- `K` with the absolute value of `v`, embedded in Mathlib's completion `K_v`. -/
def finiteSeed : WithAbs v.abv →+* v.adicCompletion K :=
  (FinitePlace.embedding v).comp (WithAbs.equiv _).toRingHom

lemma continuous_finiteSeed : Continuous (finiteSeed v) := by
  have eq (x) : ‖finiteSeed v x‖ = ‖x‖ ^ v.deg :=
    (v.abv_pow_deg x.ofAbs).symm
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [eq]
  have h : Continuous fun x : WithAbs v.abv => ‖x‖ ^ v.deg := by fun_prop
  simpa [v.deg_pos.ne'] using h.tendsto 0

/-- The completion of `K` at the place `v` of `Transcendence.Arith`, mapped onto Mathlib's `K_v`. -/
def finiteMap : v.place.Completion →+* v.adicCompletion K :=
  (UniformSpace.Completion.extensionHom _ (continuous_finiteSeed v)).comp
    v.place.completionEquiv.toRingHom

lemma finiteMap_algebraMap (x : K) :
    finiteMap v (algebraMap K _ x) = algebraMap K _ x :=
  UniformSpace.Completion.extensionHom_coe _ (continuous_finiteSeed v) (.toAbs _ x)

lemma continuous_finiteMap : Continuous (finiteMap v) :=
  (UniformSpace.Completion.continuous_extension (f := finiteSeed v)).comp
    v.place.completionEquiv_isometry.continuous

lemma norm_finiteMap (x) : ‖finiteMap v x‖ = ‖x‖ ^ v.deg := by
  refine v.place.denseRange_algebraMap.induction_on x
    (isClosed_eq (continuous_finiteMap v).norm (continuous_norm.pow _)) fun t => ?_
  rw [finiteMap_algebraMap, Place.norm_algebraMap]
  exact (v.abv_pow_deg t).symm

lemma surjective_finiteMap : Function.Surjective (finiteMap v) := by
  have proper : IsProperMap (finiteMap v) := by
    apply isProperMap_of_comp_of_t2 (continuous_finiteMap v)
      (continuous_norm.rpow_const (p := (v.deg : ℝ)⁻¹) (fun _ => .inr (by positivity)))
    convert isProperMap_dist (0 : v.place.Completion) using 1
    ext x
    rw [Function.comp_apply, norm_finiteMap, dist_zero_left,
      Real.pow_rpow_inv_natCast (norm_nonneg _) v.deg_pos.ne']
  intro y
  exact v.denseRange_algebraMap K |>.induction_on y proper.isClosedMap.isClosed_range
    (fun t => ⟨_, finiteMap_algebraMap v t⟩)

/-- A unit of the place-indexed completion has order `n` exactly when its image in `K_v` has valuation `exp(−n)`. -/
lemma valuation_finiteMap_iff (x : v.place.Completionˣ) (n : ℤ) :
    Valued.v (finiteMap v x) = WithZero.exp (-n) ↔ v.ord x = n := by
  obtain ⟨t, ht⟩ := v.exists_abv_eq_step_zpow (-n)
  let y := algebraMap K v.place.Completion t
  have hn : ‖y‖ = v.step ^ (-n) := (Place.norm_algebraMap _ _).trans ht
  have hv : Valued.v (finiteMap v y) = WithZero.exp (-n) := by
    rw [finiteMap_algebraMap]
    exact (v.valuedAdicCompletion_eq_valuation' t).trans ((v.abv_eq_step_zpow_iff t _).mp ht)
  rw [v.ord_eq_iff, ← hv, ← hn]
  rw [le_antisymm_iff, ← Valued.toNormedField.norm_le_iff,
    ← Valued.toNormedField.norm_le_iff, ← le_antisymm_iff,
    norm_finiteMap, norm_finiteMap, pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) v.deg_pos.ne']

/-- `finiteMap` on units. -/
def localUnits : v.place.Completionˣ →* (v.adicCompletion K)ˣ :=
  Units.map (finiteMap v).toMonoidHom

lemma surjective_localUnits : Function.Surjective (localUnits v) :=
  IsLocalRing.surjective_units_map_of_local_ringHom _ (surjective_finiteMap v) inferInstance

def localComponent : v.place.Completionˣ →* v.adicCompletion K :=
  (finiteMap v).toMonoidHom.comp (Units.coeHom _)

lemma continuous_localComponent : Continuous (localComponent v) :=
  (continuous_finiteMap v).comp Units.continuous_val

lemma mapsTo_localComponent :
    Set.MapsTo (localComponent v) v.place.subgroup (v.adicCompletionIntegers K) := by
  intro x hx
  rw [SetLike.mem_coe, v.mem_adicCompletionIntegers _ K]
  change Valued.v (finiteMap v x) ≤ 1
  rw [← Valued.toNormedField.norm_le_one_iff, norm_finiteMap,
    (Place.mem_subgroup_fin _ _).mp hx, one_pow]

end Finite

section Global

omit [NumberField K] in
lemma tendsto_fin : Tendsto (@Place.fin K _) cofinite cofinite :=
  Function.Injective.tendsto_cofinite (fun _ _ => Place.fin.inj)

def finiteComponent : Idele K →* IsDedekindDomain.FiniteAdeleRing (𝓞 K) K :=
  RestrictedProduct.mapAlongMonoidHom
    (B₁ := Place.subgroup)
    (B₂ := fun v : FinPlace K => v.adicCompletionIntegers K)
    _ _ Place.fin tendsto_fin localComponent (.of_forall mapsTo_localComponent)

lemma continuous_finiteComponent : Continuous (finiteComponent (K := K)) :=
  RestrictedProduct.mapAlong_continuous
    (fun v : Place K => v.Completionˣ) (fun v : FinPlace K => v.adicCompletion K)
    (A₁ := fun v => v.subgroup) (A₂ := fun v => v.adicCompletionIntegers K)
    Place.fin tendsto_fin
    (fun v : FinPlace K => localComponent v) (.of_forall mapsTo_localComponent)
    continuous_localComponent

def infiniteMap (v : InfinitePlace K) : (Place.inf v).Completion ≃+* v.Completion :=
  (Place.inf v).completionEquiv.trans (InfinitePlace.Completion.equiv v).symm

lemma continuous_infiniteMap (v : InfinitePlace K) : Continuous (infiniteMap v) :=
  (show Isometry (infiniteMap v) from Isometry.of_dist_eq fun _ _ => rfl).continuous

def infiniteComponent : Idele K →* InfiniteAdeleRing K :=
  MonoidHom.pi fun v => (infiniteMap v).toRingHom.toMonoidHom.comp
    ((Units.coeHom _).comp (Idele.eval (.inf v)))

lemma continuous_infiniteComponent : Continuous (infiniteComponent (K := K)) :=
  continuous_pi fun v => (continuous_infiniteMap v).comp
    (Units.continuous_val.comp (Idele.continuous_eval _))

/-- The place-indexed idèles of `Transcendence.Arith` mapped to the units of Mathlib's adèle ring,
`x ↦ (x_∞, x_fin)`. -/
def ideleMap : Idele K →* (AdeleRing (𝓞 K) K)ˣ :=
  (infiniteComponent.prod finiteComponent).toHomUnits

lemma continuous_ideleMap : Continuous (ideleMap (K := K)) := by
  have c := (continuous_infiniteComponent (K := K)).prodMk continuous_finiteComponent
  exact Units.continuous_iff.mpr ⟨c, c.comp continuous_inv⟩

/-- `ideleMap` sends principal idèles to principal idèles. -/
lemma ideleMap_diag (x : Kˣ) :
    ideleMap (Idele.diag x) =
      Units.map (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x := by
  apply Units.ext
  exact Prod.ext rfl (IsDedekindDomain.FiniteAdeleRing.ext K (fun v => finiteMap_algebraMap v x))

open scoped Classical in
/-- `ideleMap` sends the place-indexed single at `v` to OpenAI's `ideleSingle v`. -/
lemma ideleMap_single (v : FinPlace K) (x) :
    ideleMap (Idele.single (.fin v) x) = ideleSingle v (localUnits v x) := by
  apply Units.ext
  refine Prod.ext ?_ (IsDedekindDomain.FiniteAdeleRing.ext K ?_)
  · funext w
    change infiniteMap w ((Idele.single (.fin v) x) (.inf w)) = 1
    rw [Idele.single_ne (by simp), Units.val_one, map_one]
  · intro w
    change localComponent w (Idele.single (.fin v) x (.fin w)) =
      RestrictedProduct.mulSingle
        (IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers K) v (localComponent v x) w
    by_cases h : w = v
    · subst w
      rw [Idele.single_same, RestrictedProduct.mulSingle_eq_same]
    · rw [Idele.single_ne (by simpa), map_one, RestrictedProduct.mulSingle_eq_of_ne _ _ h]

end Global


/-! ## The character pulled back to the place-indexed idèles -/

section Rat

open scoped Classical

variable (ψ : HeckeCharacter ℚ)

/-- `ψ` pulled back to the place-indexed idèles along `ideleMap`. -/
def phi : Idele ℚ →* ℂ := ψ.character.toMonoidHom.comp ideleMap

lemma continuous_phi : Continuous (phi ψ) :=
  ψ.character.continuous.comp continuous_ideleMap

lemma phi_diag (x : ℚˣ) : phi ψ (Idele.diag x) = 1 := by
  change ψ.character (ideleMap (Idele.diag x)) = 1
  rw [ideleMap_diag]
  exact ψ.principal x

lemma phi_single (v : FinPlace ℚ) (x : v.place.Completionˣ) :
    phi ψ (Idele.single (.fin v) x) = ψ.character (ideleSingle v (localUnits v x)) :=
  congrArg ψ.character (ideleMap_single v x)

/-- The kernel of `ψ` is open: `ψ` is continuous with values in the `n`-th roots of unity. -/
lemma isOpen_ker_phi : IsOpen ((phi ψ).ker : Set (Idele ℚ)) := by
  obtain ⟨n, hn, h⟩ := ψ.finite_order
  let S : Finset ℂ := ((Polynomial.nthRoots n (1 : ℂ)).toFinset).erase 1
  have hS : IsClosed (S : Set ℂ) := S.finite_toSet.isClosed
  convert hS.isOpen_compl.preimage (continuous_phi ψ) using 1
  ext x
  have hx : phi ψ x ∈ (Polynomial.nthRoots n (1 : ℂ)).toFinset :=
    Multiset.mem_toFinset.mpr ((Polynomial.mem_nthRoots hn).mpr (h _))
  simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_preimage, Set.mem_compl_iff,
    S, Finset.mem_erase, not_and]
  exact ⟨fun h1 h2 => (h2 h1).elim, fun h' => by_contra fun h2 => h' h2 hx⟩

/-- At every place `w`, `ψ` is trivial on the local units within some `ε` of `1`. -/
lemma exists_ball (w : Place ℚ) : ∃ ε > 0, ∀ y : w.Completionˣ,
    ‖(y : w.Completion) - 1‖ < ε → phi ψ (Idele.single w y) = 1 := by
  let U : Set w.Completionˣ := Idele.single w ⁻¹' ((phi ψ).ker : Set (Idele ℚ))
  have hU : IsOpen U := (isOpen_ker_phi ψ).preimage (Idele.continuous_single w)
  have hV : IsOpen (Units.val '' U) := Units.isOpenEmbedding_val.isOpenMap U hU
  have h1 : (1 : w.Completion) ∈ Units.val '' U := ⟨1, by simp [U], rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV 1 h1
  refine ⟨ε, hε, fun y hy => ?_⟩
  obtain ⟨y', hy', e⟩ := hball (by rwa [Metric.mem_ball, dist_eq_norm])
  rw [Units.val_injective e] at hy'
  exact hy'

/-- At every place `w`, `ψ` takes the same value at local units `y, z` with `‖z‖ = 1` and `‖y − z‖ < ε`. -/
lemma exists_near (w : Place ℚ) : ∃ ε > 0, ∀ y z : w.Completionˣ, ‖(z : w.Completion)‖ = 1 →
    ‖(y : w.Completion) - z‖ < ε → phi ψ (Idele.single w y) = phi ψ (Idele.single w z) := by
  obtain ⟨ε, hε, h⟩ := exists_ball ψ w
  refine ⟨ε, hε, fun y z hz hyz => ?_⟩
  have e : y = z * (z⁻¹ * y) := by group
  have hn : ‖((z⁻¹ * y : w.Completionˣ) : w.Completion) - 1‖ < ε := by
    have : ((z⁻¹ * y : w.Completionˣ) : w.Completion) - 1 = (z : w.Completion)⁻¹ * (y - z) := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_sub, inv_mul_cancel₀ z.ne_zero]
    rw [this, norm_mul, norm_inv, hz, inv_one, one_mul]
    exact hyz
  rw [e, map_mul, map_mul, h _ hn, mul_one]


lemma norm_diag_inf_sub_one (u : InfinitePlace ℚ) (x : ℚˣ) :
    ‖((Idele.diag x (.inf u) : (Place.inf u).Completionˣ) : (Place.inf u).Completion) - 1‖ =
      ‖((x : ℚ) - 1 : ℚ)‖ := by
  have h := Place.norm_algebraMap (Place.inf u) ((x : ℚ) - 1)
  rw [map_sub, map_one, Place.abv_inf] at h
  rw [Idele.diag_apply_val, h]
  have := u.map_ratCast ((x : ℚ) - 1)
  rw [Rat.cast_id] at this
  exact this

/-- At the infinite place, `ψ` is trivial on every positive integer `m`: `m = ∏_{M ≤ k < mM} (k + 1)/k` with each factor
within `1/M` of `1`. -/
lemma phi_inf_nat (u : InfinitePlace ℚ) (x : ℚˣ) (m : ℕ) (hx : (x : ℚ) = m) :
    phi ψ (Idele.single (.inf u) (Idele.diag x (.inf u))) = 1 := by
  obtain ⟨ε, hε, h⟩ := exists_ball ψ (.inf u)
  let g : ℚˣ →* ℂ :=
    (phi ψ).comp ((Idele.single (.inf u)).comp ((Idele.eval (.inf u)).comp Idele.diag))
  have hg : ∀ y, g y = phi ψ (Idele.single (.inf u) (Idele.diag y (.inf u))) := fun _ => rfl
  rw [← hg]
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  have hM0 : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hMn : M ≠ 0 := by rintro rfl; simp at hM0
  have hM0' : (M : ℚ) ≠ 0 := by exact_mod_cast hMn
  have step : ∀ (y z : ℚˣ) (k : ℕ), (y : ℚ) = k → (z : ℚ) = k + 1 → 1 / ε < k → g z = g y := by
    intro y z k hy hz hk
    have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
    have hkq : (k : ℚ) ≠ 0 := by
      have : k ≠ 0 := by rintro rfl; simp at hk0
      exact_mod_cast this
    have e : z = y * (y⁻¹ * z) := by group
    have hn : ‖((Idele.diag (y⁻¹ * z) (.inf u) : (Place.inf u).Completionˣ) :
        (Place.inf u).Completion) - 1‖ < ε := by
      rw [norm_diag_inf_sub_one]
      have : (((y⁻¹ * z : ℚˣ) : ℚ) - 1 : ℚ) = 1 / k := by
        rw [Units.val_mul, Units.val_inv_eq_inv_val, hy, hz]
        field_simp
        ring
      rw [this, ← Rat.norm_cast_real, Real.norm_eq_abs]
      push_cast
      rw [abs_of_pos (by positivity)]
      rw [div_lt_iff₀ hk0]
      rw [div_lt_iff₀ hε] at hk
      linarith
    rw [e, map_mul, hg (y⁻¹ * z), h _ hn, mul_one]
  have ind : ∀ j : ℕ, ∀ y : ℚˣ, (y : ℚ) = (M + j : ℕ) → g y = g (Units.mk0 (M : ℚ) hM0') := by
    intro j
    induction j with
    | zero =>
      intro y hy
      congr 1
      exact Units.ext (by simpa using hy)
    | succ j ih =>
      intro y hy
      have hj : ((M + j : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [step (Units.mk0 _ hj) y (M + j) rfl (by rw [hy]; push_cast; ring)
        (by push_cast; linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])]
      exact ih _ rfl
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hx
  have key := ind ((m - 1) * M) (x * Units.mk0 (M : ℚ) hM0') (by
    rw [Units.val_mul, hx, Units.val_mk0]
    have : M + (m - 1) * M = m * M := by
      obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      simp [Nat.succ_mul, add_comm]
    rw [this]
    push_cast
    ring)
  rw [map_mul] at key
  have hne : g (Units.mk0 (M : ℚ) hM0') ≠ 0 := by
    intro h0
    have := map_mul g (Units.mk0 (M : ℚ) hM0') (Units.mk0 (M : ℚ) hM0')⁻¹
    rw [mul_inv_cancel, map_one, h0, zero_mul] at this
    exact one_ne_zero this
  calc g x = g x * g (Units.mk0 (M : ℚ) hM0') / g (Units.mk0 (M : ℚ) hM0') := by
        field_simp
    _ = 1 := by rw [key, div_self hne]

/-- At a finite place `p` there is `k > 0` such that `ψ` takes the same value at the local components of two integers
`m ≡ m'` mod `p^k` with `p ∤ m'`. -/
lemma exists_pow (p : FinPlace ℚ) : ∃ k : ℕ, 0 < k ∧ ∀ (x y : ℚˣ) (m m' : ℤ), (x : ℚ) = m →
    (y : ℚ) = m' → ¬ ((p.resPrime : ℕ) : ℤ) ∣ m' → ((p.resPrime : ℕ) : ℤ) ^ k ∣ m - m' →
    phi ψ (Idele.single (.fin p) (Idele.diag x (.fin p))) =
      phi ψ (Idele.single (.fin p) (Idele.diag y (.fin p))) := by
  obtain ⟨ε, hε, h⟩ := exists_near ψ (.fin p)
  have hlt := p.abv_resPrime_lt_one
  obtain ⟨k₀, hk₀⟩ := exists_pow_lt_of_lt_one hε hlt
  have hint : ∀ n : ℤ, p.abv (n : ℚ) ≤ 1 := fun n => p.isNonarchimedean.apply_intCast_le_one
  refine ⟨k₀ + 1, Nat.succ_pos _, fun x y m m' hx hy hm' hdiv => h _ _ ?_ ?_⟩
  · rw [Idele.diag_apply_val, Place.norm_algebraMap, Place.abv_fin, hy]
    refine le_antisymm (hint m') (not_lt.mp fun hl => hm' ?_)
    have := (p.abv_lt_one_iff (m' : 𝓞 ℚ)).mp (by simpa using hl)
    exact (p.intCast_mem m').mp this
  · rw [Idele.diag_apply_val, Idele.diag_apply_val, ← map_sub, Place.norm_algebraMap, Place.abv_fin,
      hx, hy]
    obtain ⟨t, ht⟩ := hdiv
    rw [← Int.cast_sub, ht, Int.cast_mul, Int.cast_pow, map_mul, map_pow]
    have h0 : 0 ≤ p.abv ((p.resPrime : ℕ) : ℚ) := p.abv.nonneg _
    have h1 : p.abv ((p.resPrime : ℕ) : ℚ) ≤ 1 := hlt.le
    calc p.abv (((p.resPrime : ℕ) : ℤ) : ℚ) ^ (k₀ + 1) * p.abv (t : ℚ)
        ≤ p.abv ((p.resPrime : ℕ) : ℚ) ^ (k₀ + 1) * 1 := by
          push_cast
          exact mul_le_mul_of_nonneg_left (hint t) (pow_nonneg h0 _)
      _ ≤ p.abv ((p.resPrime : ℕ) : ℚ) ^ k₀ := by
          rw [mul_one, pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg h0 _) h1
      _ < ε := hk₀


/-- **The Dirichlet character of `ψ`, place-indexed form**: there are `N ≠ 0` and `χ` mod `N` such that at every
finite place `v` with residue prime `q` prime to `N`, `ψ` is trivial on the local units at `v` and equals `χ(q)` at
every unit of order `1`. -/
theorem exists_dirichlet : ∃ (N : ℕ) (_ : NeZero N) (χ : DirichletCharacter ℂ N), ∀ v : FinPlace ℚ,
    (v.resPrime : ℕ).Coprime N →
      (∀ x : v.place.Completionˣ, x ∈ v.place.subgroup → phi ψ (Idele.single (.fin v) x) = 1) ∧
      ∀ x : v.place.Completionˣ, v.ord x = 1 →
        phi ψ (Idele.single (.fin v) x) = χ ((v.resPrime : ℕ) : ZMod N) := by
  have hE := Idele.eventually_single_le (isOpen_ker_phi ψ)
  rw [Place.eventually_iff_fin] at hE
  set S : Finset (FinPlace ℚ) := (Filter.eventually_cofinite.mp hE).toFinset with hSdef
  have hS : ∀ v : FinPlace ℚ, v ∉ S → ∀ x : v.place.Completionˣ, x ∈ v.place.subgroup →
      phi ψ (Idele.single (.fin v) x) = 1 := by
    intro v hv x hx
    have hv' : (Place.fin v).subgroup ≤ ((phi ψ).ker).comap (Idele.single (.fin v)) := by
      by_contra hc
      exact hv ((Set.Finite.mem_toFinset _).mpr hc)
    exact hv' hx
  choose k hk0 hk using exists_pow ψ
  set N : ℕ := ∏ p ∈ S, (p.resPrime : ℕ) ^ k p with hNdef
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => pow_ne_zero _ p.resPrime.property.ne_zero
  have : NeZero N := ⟨hN0⟩
  have hdvdN : ∀ p ∈ S, (p.resPrime : ℕ) ∣ N := fun p hp =>
    (dvd_pow_self _ (hk0 p).ne').trans (Finset.dvd_prod_of_mem _ hp)
  have hnot : ∀ (p : FinPlace ℚ) (m : ℕ), p ∈ S → m.Coprime N → ¬ (p.resPrime : ℕ) ∣ m := by
    intro p m hp hm hd
    exact p.resPrime.property.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (hm.coprime_dvd_left hd) (hdvdN p hp))
  let G : ℚˣ →* ℂ :=
    ∏ p ∈ S, (phi ψ).comp ((Idele.single (.fin p)).comp ((Idele.eval (.fin p)).comp Idele.diag))
  have hG : ∀ x, G x = ∏ p ∈ S, phi ψ (Idele.single (.fin p) (Idele.diag x (.fin p))) := by
    intro x
    simp only [G, MonoidHom.finsetProd_apply]
    rfl
  have hcong : ∀ (x y : ℚˣ) (m m' : ℕ), (x : ℚ) = m → (y : ℚ) = m' → m'.Coprime N →
      (m : ZMod N) = m' → G x = G y := by
    intro x y m m' hx hy hc he
    rw [hG, hG]
    refine Finset.prod_congr rfl fun p hp => hk p x y m m' (by exact_mod_cast hx) (by exact_mod_cast hy)
      (fun hd => hnot p m' hp hc (Int.natCast_dvd_natCast.mp hd)) ?_
    have h1 : (N : ℤ) ∣ (m : ℤ) - m' := by
      have := (ZMod.intCast_eq_intCast_iff_dvd_sub (m' : ℤ) (m : ℤ) N).mp (by exact_mod_cast he.symm)
      exact this
    refine dvd_trans ?_ h1
    exact_mod_cast Finset.dvd_prod_of_mem (fun p => (p.resPrime : ℕ) ^ k p) hp
  let L : (ZMod N)ˣ → ℚˣ := fun a => Units.mk0 ((((a : ZMod N).val + N : ℕ)) : ℚ)
    (Nat.cast_ne_zero.mpr (by omega))
  have hL : ∀ a, ((L a : ℚˣ) : ℚ) = (((a : ZMod N).val + N : ℕ) : ℚ) := fun a => rfl
  have hLc : ∀ a : (ZMod N)ˣ, ((a : ZMod N).val + N).Coprime N := fun a =>
    Nat.coprime_add_self_left.mpr (ZMod.val_coe_unit_coprime a)
  have hLz : ∀ a : (ZMod N)ˣ, ((((a : ZMod N).val + N : ℕ)) : ZMod N) = a := by
    intro a
    simp
  let f : (ZMod N)ˣ →* ℂ :=
    { toFun := fun a => (G (L a))⁻¹
      map_one' := by
        rw [hcong (L 1) 1 _ 1 (hL 1) (by simp) (Nat.coprime_one_left N) (by rw [hLz]; simp), map_one,
          inv_one]
      map_mul' := by
        intro a b
        rw [hcong (L (a * b)) (L a * L b) _ (((a : ZMod N).val + N) * ((b : ZMod N).val + N)) (hL _)
          (by rw [Units.val_mul, hL, hL]; push_cast; ring) (Nat.Coprime.mul_left (hLc a) (hLc b))
          (by rw [hLz, Nat.cast_mul, hLz, hLz, Units.val_mul]), map_mul, mul_inv] }
  let χ : DirichletCharacter ℂ N := MulChar.ofUnitHom f.toHomUnits
  have hχ : ∀ m : ℕ, m.Coprime N → ∀ x : ℚˣ, (x : ℚ) = m → χ (m : ZMod N) = (G x)⁻¹ := by
    intro m hm x hx
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime m N).mpr hm
    rw [← hu, MulChar.ofUnitHom_coe, MonoidHom.coe_toHomUnits]
    change (G (L u))⁻¹ = (G x)⁻¹
    rw [hcong (L u) x _ m (hL u) hx hm (by rw [hLz, hu])]
  refine ⟨N, inferInstance, χ, fun v hv => ?_⟩
  have hvS : v ∉ S := fun h => hnot v _ h hv dvd_rfl
  refine ⟨hS v hvS, fun x hx => ?_⟩
  set q := Idele.CycloRat.base v with hq
  have hqv : (q : ℚ) = (v.resPrime : ℕ) := rfl
  have hprinc := (Idele.hasProd_single (Idele.diag q)).map (phi ψ) (continuous_phi ψ)
  rw [phi_diag] at hprinc
  set T : Finset (Place ℚ) := insert (.fin v) (S.image Place.fin) with hT
  have hTone : ∀ w ∉ T, ((phi ψ) ∘ fun w => Idele.single w (Idele.diag q w)) w = 1 := by
    intro w hw
    simp only [Function.comp_apply]
    cases w with
    | inf u => exact phi_inf_nat ψ u q _ hqv
    | fin p =>
      have hpv : p ≠ v := fun h => hw (by simp [hT, h])
      have hpS : p ∉ S := fun h => hw (by simp [hT, h])
      refine hS p hpS _ ((Place.mem_subgroup_fin _ _).mpr ?_)
      exact Idele.CycloRat.normDiag_ne v p hpv
  have h1 := (hasProd_prod_of_ne_finset_one hTone).unique hprinc
  rw [hT, Finset.prod_insert (by simpa using hvS),
    Finset.prod_image (fun a _ b _ h => Place.fin.inj h)] at h1
  simp only [Function.comp_apply] at h1
  rw [← hG] at h1
  have hx' : phi ψ (Idele.single (.fin v) x) = phi ψ (Idele.single (.fin v) (Idele.diag q (.fin v))) := by
    have hmem : x * (Idele.diag q (.fin v))⁻¹ ∈ (Place.fin v).subgroup := by
      rw [Place.mem_subgroup_fin, Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, norm_inv]
      have h2 := Idele.CycloRat.normDiag v
      simp only [FinPlace.place_eq] at h2
      rw [h2, v.norm_eq, hx, zpow_neg, zpow_one, inv_inv]
      exact inv_mul_cancel₀ v.step_pos.ne'
    have e : x = (x * (Idele.diag q (.fin v))⁻¹) * Idele.diag q (.fin v) := by group
    rw [e, map_mul, map_mul, hS v hvS _ hmem, one_mul]
  rw [hx', hχ _ hv q hqv]
  exact eq_inv_of_mul_eq_one_left h1

end Rat

end RH.BilliardBound.HeckeDirichlet

namespace RH.BilliardBound

open Complex Real
open RH.OpenAIERH (HeckeCharacter FinitePrime IsUnramifiedAt ideleSingle)
open OAI.NumberTheory.Transcendence.Arith

/-- **Every finite-order Hecke character of `ℚ` comes from a Dirichlet character**: for every finite-order idèle-class
character `ψ` of `ℚ` there are `N ≠ 0` and a Dirichlet character `χ` mod `N` such that at every prime `v` of `𝓞 ℚ` with
`N(v)` prime to `N`, `ψ` is trivial on the local units of `ℚ_v` and `ψ(ϖ) = χ(N(v))` at every uniformizer `ϖ` of `ℚ_v`.
On the proof path: it is the converse of the record's node `RH.OpenAIERH.HeckeOfDirichlet`, the Dirichlet–Hecke
correspondence over `ℚ`. -/
theorem dirichlet_of_hecke (ψ : HeckeCharacter ℚ) :
    ∃ (N : ℕ) (_ : NeZero N) (χ : DirichletCharacter ℂ N), ∀ v : FinitePrime ℚ,
      IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) →
        IsUnramifiedAt ψ v ∧ ∀ x : (v.adicCompletion ℚ)ˣ, Valued.v x.val = WithZero.exp (-1 : ℤ) →
          ψ.character (ideleSingle v x) = χ ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) := by
  obtain ⟨N, hN, χ, h⟩ := HeckeDirichlet.exists_dirichlet ψ
  refine ⟨N, hN, χ, fun (v : FinPlace ℚ) hv => ?_⟩
  have hn : Ideal.absNorm v.asIdeal = (v.resPrime : ℕ) := Idele.CycloRat.absNorm v
  rw [hn] at hv ⊢
  obtain ⟨h1, h2⟩ := h v ((ZMod.isUnit_iff_coprime _ N).mp hv)
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := HeckeDirichlet.surjective_localUnits v x
    have hy : v.ord y = 0 :=
      (HeckeDirichlet.valuation_finiteMap_iff v y 0).mp (by rw [neg_zero, WithZero.exp_zero]; exact hx)
    rw [← HeckeDirichlet.phi_single]
    exact h1 y ((Place.mem_subgroup_fin _ _).mpr (by rw [v.norm_eq, hy]; simp))
  · obtain ⟨y, rfl⟩ := HeckeDirichlet.surjective_localUnits v x
    rw [← HeckeDirichlet.phi_single]
    exact h2 y ((HeckeDirichlet.valuation_finiteMap_iff v y 1).mp hx)

/-- **No finite-order idèle-class character of `ℚ` twisted by `|·|^{it}` glues an odd Hecke wave**: for no
finite-order Hecke character `η` of `ℚ` and real `t` is `λ_{N(v)}/√N(v) = η(ϖ)N(v)^{it} + η(ϖ)⁻¹N(v)^{−it}` at every
prime `v` where `η` is unramified and every uniformizer `ϖ` of `ℚ_v`. By `dirichlet_of_hecke` such an `η` is a
Dirichlet character `χ` at the primes prime to its modulus, which `HeckeWave.no_twisted_eisenstein` excludes. On the
proof path: Hartnoll–Yang's eq. 117 asks for a global adelic character gluing the wave's local characters; none of
finite order does. -/
theorem HeckeWave.no_hecke_character {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam)
    (η : HeckeCharacter ℚ) (t : ℝ) :
    ¬ ∀ v : FinitePrime ℚ, IsUnramifiedAt η v → ∀ x : (v.adicCompletion ℚ)ˣ,
      Valued.v x.val = WithZero.exp (-1 : ℤ) →
        lam (Ideal.absNorm v.asIdeal) / (√(Ideal.absNorm v.asIdeal : ℝ) : ℂ) =
          η.character (ideleSingle v x) * (Ideal.absNorm v.asIdeal : ℂ) ^ ((t : ℂ) * I) +
            (η.character (ideleSingle v x))⁻¹ * (Ideal.absNorm v.asIdeal : ℂ) ^ (-((t : ℂ) * I)) := by
  intro hall
  obtain ⟨N, hN, χ, hχ⟩ := dirichlet_of_hecke η
  refine h.no_twisted_eisenstein χ t fun p hp hc => ?_
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, hv⟩ : PPlace ℚ p := Classical.arbitrary _
  have hn : Ideal.absNorm v.asIdeal = p := (Idele.CycloRat.absNorm v).trans hv
  have hu : IsUnit ((Ideal.absNorm v.asIdeal : ℕ) : ZMod N) := by
    rw [hn]
    exact (ZMod.isUnit_iff_coprime p N).mpr hc
  obtain ⟨hun, hval⟩ := hχ v hu
  have hx : Valued.v (HeckeDirichlet.localUnits v v.uniformizer).val = WithZero.exp (-1 : ℤ) :=
    (HeckeDirichlet.valuation_finiteMap_iff v _ 1).mpr v.ord_uniformizer
  have e := hall v hun _ hx
  rw [hval _ hx, hn] at e
  rw [e, MulChar.inv_apply_eq_inv']

end RH.BilliardBound
