import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Symmetry
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Bumps

/-!
# The reflection group and the Hecke operators on the state space of `N` points

A state of `N` points is a function on `N` copies of the open table. `extN G` is its extension to `N` points of the half
plane, odd in each point under the reflection group `W`; it is `RH.BilliardBound.ext` in every variable.

* `extN_oddEach`, `extN_diag`: a reflection acting on one point multiplies the extension by its sign, and an element of
  `W` acting on all the points at once multiplies it by `χ^N`.
* `pull A`: `G ↦ extN G ∘ (α_1, …, α_N)` for upper-triangular maps `α_k`, a bounded operator on `L²` of the table to the
  power `N`.
* `heckeOne i p`: the Hecke operator `T_p` at the point `i`; `heckeAll p`: the diagonal one, the same map of `T_p` applied
  to all the points and the sum restricted to the table. `heckeOne_ae`, `heckeAll_ae`: they are `heckeH i p` and
  `heckeDiag p` of the extension.
* `heckeOne_prodVec`: on a product `heckeOne i p` acts by the tree's `Hop p` on the factor `i`; `heckeOne_waveBasis`: the
  products of waves are its eigenvectors.

On the proof path: the operators whose commutation with the coupled Hamiltonian is decided in `StateSymmetry`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.HeckeTau

open scoped Topology ENNReal NNReal ComplexConjugate InnerProductSpace

variable {N : ℕ}

/-! ## 1. The odd extension in each point -/

/-- The point has a representative in the open table; the others are on images of the walls. -/
def Good (w : ℍ) : Prop := ∃ g : W, g • w ∈ tile

theorem ae_good : ∀ᵐ w ∂(volume : Measure ℍ), Good w := isFundamentalDomain_tile.ae_covers

theorem foldT_mem {w : ℍ} (h : Good w) : foldT w ∈ tile := by
  obtain ⟨g, hg⟩ := h; rwa [foldT_of_mem hg]

theorem foldT_not {w : ℍ} (h : ¬Good w) : foldT w = w := by unfold foldT; exact dif_neg h

theorem foldT_tile {w : ℍ} (h : w ∈ tile) : foldT w = w := by
  have := foldT_of_mem (z := w) (g := 1) (by rwa [one_smul])
  rwa [one_smul] at this

/-- The sign of the element of `W` that carries the point into the table, `0` on the images of the walls. -/
def sgT (w : ℍ) : ℂ := ext (fun _ => 1) w

theorem ext_eq (f : ℍ → ℂ) (w : ℍ) : ext f w = sgT w * f (foldT w) := by
  by_cases h : Good w
  · obtain ⟨g, hg⟩ := h
    rw [sgT, ext_of_mem hg, ext_of_mem hg, foldT_of_mem hg, mul_one]
  · rw [sgT, ext_of_not h, ext_of_not h, zero_mul]

theorem sgT_tile {w : ℍ} (h : w ∈ tile) : sgT w = 1 := ext_of_mem_tile h

theorem norm_sgT_le (w : ℍ) : ‖sgT w‖ ≤ 1 := by
  by_cases h : Good w
  · obtain ⟨g, hg⟩ := h
    rw [sgT, ext_of_mem hg, mul_one, norm_chi]
  · rw [sgT, ext_of_not h, norm_zero]; exact zero_le_one

theorem measurable_sgT : Measurable sgT := measurable_ext measurable_const

theorem measurable_foldT : Measurable foldT := by
  intro S hS
  have hg : ∀ g : W, MeasurableSet ((fun w : ℍ => g • w) ⁻¹' tile) := fun g =>
    (measurable_const_smul g) measurableSet_tile
  have e : foldT ⁻¹' S = (⋃ g : W, (fun w : ℍ => g • w) ⁻¹' tile ∩ (fun w => g • w) ⁻¹' S) ∪
      ((⋃ g : W, (fun w : ℍ => g • w) ⁻¹' tile)ᶜ ∩ S) := by
    ext1 w
    by_cases h : Good w
    · obtain ⟨g, hw⟩ := h
      constructor
      · intro h1
        refine Or.inl (mem_iUnion.2 ⟨g, hw, ?_⟩)
        rwa [mem_preimage, foldT_of_mem hw] at h1
      · rintro (h1 | h1)
        · obtain ⟨a, ha, hb⟩ := mem_iUnion.1 h1
          rwa [mem_preimage, foldT_of_mem ha]
        · exact absurd (mem_iUnion.2 ⟨g, hw⟩) h1.1
    · constructor
      · intro h1
        refine Or.inr ⟨fun h2 => h (mem_iUnion.1 h2), ?_⟩
        rwa [mem_preimage, foldT_not h] at h1
      · rintro (h1 | h1)
        · obtain ⟨a, ha, -⟩ := mem_iUnion.1 h1
          exact absurd ⟨a, ha⟩ h
        · rw [mem_preimage, foldT_not h]
          exact h1.2
  rw [e]
  exact (MeasurableSet.iUnion fun g => (hg g).inter ((measurable_const_smul g) hS)).union
    ((MeasurableSet.iUnion hg).compl.inter hS)

/-- **The extension of a function of `N` points of the table to the half planes, odd in each point.** -/
def extN (G : (Fin N → ℍ) → ℂ) (z : Fin N → ℍ) : ℂ := (∏ k, sgT (z k)) * G fun k => foldT (z k)

theorem extN_tile (G : (Fin N → ℍ) → ℂ) {z : Fin N → ℍ} (h : ∀ k, z k ∈ tile) : extN G z = G z := by
  have e : (fun k => foldT (z k)) = z := funext fun k => foldT_tile (h k)
  rw [extN, e, Finset.prod_eq_one fun k _ => sgT_tile (h k), one_mul]

/-- As a function of one point it is the odd extension of the tree. -/
theorem extN_update (G : (Fin N → ℍ) → ℂ) (z : Fin N → ℍ) (i : Fin N) (w : ℍ) :
    extN G (Function.update z i w) =
      ext (fun v => (∏ k ∈ Finset.univ.erase i, sgT (z k)) * G (Function.update (fun k => foldT (z k)) i v)) w := by
  rw [ext_eq, extN, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  have e1 : ∏ k ∈ Finset.univ.erase i, sgT (Function.update z i w k) = ∏ k ∈ Finset.univ.erase i, sgT (z k) :=
    Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have e2 : (fun k => foldT (Function.update z i w k)) = Function.update (fun k => foldT (z k)) i (foldT w) := by
    funext k
    by_cases hk : k = i
    · subst hk; simp
    · simp [Function.update_of_ne hk]
  rw [e1, e2, mul_assoc]

/-- **The extension is odd in each point.** -/
theorem extN_oddEach (G : (Fin N → ℍ) → ℂ) : OddEach (extN G) := fun i z => by
  rw [funext (extN_update G z i)]; exact ext_odd _

theorem sgT_smul (g : W) (w : ℍ) : sgT (g • w) = (chi g : ℂ) * sgT w := ext_odd _ g w

theorem foldT_smul (g : W) {w : ℍ} (h : Good w) : foldT (g • w) = foldT w := by
  obtain ⟨a, ha⟩ := h
  have h1 : (a * g⁻¹) • g • w ∈ tile := by rwa [smul_smul, inv_mul_cancel_right]
  rw [foldT_of_mem ha, foldT_of_mem h1, smul_smul, inv_mul_cancel_right]

/-- **The diagonal action of `W` on the states**: an element `g` acting on all the points at once multiplies the extension
of a state by `χ(g)^N`. -/
theorem extN_diag (G : (Fin N → ℍ) → ℂ) (g : W) (z : Fin N → ℍ) :
    extN G (fun k => g • z k) = (chi g : ℂ) ^ N * extN G z := by
  have e : ∏ k, sgT (g • z k) = (chi g : ℂ) ^ N * ∏ k, sgT (z k) := by
    simp only [sgT_smul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  by_cases h : ∀ k, Good (z k)
  · rw [extN, extN, e, mul_assoc]
    simp only [fun k => foldT_smul g (h k)]
  · push Not at h
    obtain ⟨k, hk⟩ := h
    have h0 : ∏ k, sgT (z k) = 0 := Finset.prod_eq_zero (Finset.mem_univ k) (by rw [sgT, ext_of_not hk])
    rw [extN, extN, e, h0]; simp

theorem extN_prod (f : Fin N → ℍ → ℂ) (z : Fin N → ℍ) :
    extN (fun z => ∏ k, f k (z k)) z = ∏ k, ext (f k) (z k) := by
  rw [extN, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun k _ => (ext_eq _ _).symm

/-! ## 2. The maps and the measure -/

/-- An upper-triangular map `(a z + b)/d` by its entries. -/
abbrev TriMap := ℕ+ × ℕ+ × ℤ

/-- The map. -/
def TriMap.act (A : TriMap) (z : ℍ) : ℍ := gen A.1 A.2.1 A.2.2 z

/-- One map at each point. -/
def actN (A : Fin N → TriMap) (z : Fin N → ℍ) : Fin N → ℍ := fun k => (A k).act (z k)

theorem act_one (z : ℍ) : TriMap.act (1, 1, 0) z = z := gen_ext (by simp)

theorem measurable_act (A : TriMap) : Measurable A.act := (continuous_gen _ _ _).measurable

theorem ae_act {P : ℍ → Prop} (A : TriMap) (h : ∀ᵐ w ∂(volume : Measure ℍ), P w) : ∀ᵐ z ∂muT, P (A.act z) :=
  ae_restrict_of_ae ((measurePreserving_gen A.1 A.2.1 A.2.2).quasiMeasurePreserving.ae h)

/-- The bound of the multiplicity of one map folded into the table. -/
def mult (A : TriMap) : ℝ≥0 := (((A.1 * A.2.1 : ℕ+) : ℕ) ^ 4 : ℕ)

theorem map_fold_le (A : TriMap) : Measure.map (fun z => foldT (A.act z)) muT ≤ mult A • muT := by
  refine Measure.le_intro fun S hS _ => ?_
  have hm : Measurable fun z => foldT (A.act z) := measurable_foldT.comp (measurable_act A)
  let F : ℍ → ℂ := ext (S.indicator fun _ => 1)
  have hF : Measurable F := measurable_ext (measurable_const.indicator hS)
  have h1 := lintegral_comp_le (amat A.1 A.2.1 A.2.2) (A.1 * A.2.1).pos (amat_det _ _ _) (agl A.1 A.2.1 A.2.2)
    (agl_val _ _ _) (G := fun z => ‖F z‖ₑ) hF.enorm fun g z => by rw [(ext_odd _).enorm]
  have h2 : ∫⁻ z in tile, ‖F z‖ₑ = muT S := by
    rw [← lintegral_indicator_one hS]
    refine setLIntegral_congr_fun measurableSet_tile fun z hz => ?_
    simp only [F]
    rw [ext_of_mem_tile hz]
    by_cases h : z ∈ S
    · rw [indicator_of_mem h, indicator_of_mem h]; simp
    · rw [indicator_of_notMem h, indicator_of_notMem h]; simp
  have h3 : muT ((fun z => foldT (A.act z)) ⁻¹' S) = ∫⁻ z in tile, ‖F (agl A.1 A.2.1 A.2.2 • z)‖ₑ := by
    rw [← lintegral_indicator_one (hm hS)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_act A ae_good] with z hz
    obtain ⟨g, hg⟩ := hz
    have e : F (A.act z) = chi g * S.indicator (fun _ => (1 : ℂ)) (g • A.act z) := ext_of_mem hg
    show _ = ‖F (A.act z)‖ₑ
    rw [e, enorm_mul, ← ofReal_norm (chi g : ℂ), norm_chi, ENNReal.ofReal_one, one_mul]
    by_cases h : g • A.act z ∈ S
    · rw [indicator_of_mem h, indicator_of_mem (by rwa [mem_preimage, foldT_of_mem hg])]; simp
    · rw [indicator_of_notMem h, indicator_of_notMem (by rwa [mem_preimage, foldT_of_mem hg])]; simp
  rw [Measure.map_apply hm hS, h3, Measure.smul_apply, ← h2]
  refine h1.trans (le_of_eq ?_)
  rw [ENNReal.smul_def, smul_eq_mul, mult]
  push_cast
  rfl

theorem pi_le_pi {μ ν : Fin N → Measure ℍ} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] (h : ∀ i, μ i ≤ ν i) :
    Measure.pi μ ≤ Measure.pi ν := by
  have h1 : (Measure.pi μ).toOuterMeasure ≤ OuterMeasure.pi fun i => (ν i).toOuterMeasure := by
    rw [OuterMeasure.le_pi]
    intro s _
    show Measure.pi μ (Set.pi univ s) ≤ _
    rw [Measure.pi_pi]
    exact Finset.prod_le_prod' fun i _ => h i (s i)
  refine Measure.le_intro fun s hs _ => ?_
  refine (h1 s).trans (le_of_eq ?_)
  rw [Measure.pi_def, toMeasure_apply _ _ hs]

/-- The folded map at every point. -/
def foldN (A : Fin N → TriMap) (z : Fin N → ℍ) : Fin N → ℍ := fun k => foldT (actN A z k)

theorem measurable_foldN (A : Fin N → TriMap) : Measurable (foldN A) :=
  measurable_pi_lambda _ fun k => measurable_foldT.comp ((measurable_act (A k)).comp (measurable_pi_apply k))

theorem map_foldN_le (A : Fin N → TriMap) : Measure.map (foldN A) (muN N) ≤ (∏ k, mult (A k)) • muN N := by
  have hm : ∀ k, Measurable fun z => foldT ((A k).act z) := fun k => measurable_foldT.comp (measurable_act (A k))
  have h1 : Measure.map (foldN A) (muN N) = Measure.pi fun k => Measure.map (fun z => foldT ((A k).act z)) muT :=
    Measure.pi_map_pi (μ := fun _ : Fin N => muT) (f := fun k z => foldT ((A k).act z)) fun k => (hm k).aemeasurable
  have h2 : (Measure.pi fun k => mult (A k) • muT) = (∏ k, mult (A k)) • muN N := by
    refine Measure.pi_eq fun s _ => ?_
    simp only [Measure.smul_apply, Measure.pi_pi, ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib]
    push_cast
    rfl
  rw [h1, ← h2]
  exact pi_le_pi fun k => map_fold_le (A k)

theorem qmp_foldN (A : Fin N → TriMap) : Measure.QuasiMeasurePreserving (foldN A) (muN N) (muN N) :=
  ⟨measurable_foldN A, (Measure.absolutelyContinuous_of_le (map_foldN_le A)).trans
    (Measure.smul_absolutelyContinuous)⟩

/-! ## 3. The operators -/

theorem extN_act_ae (A : Fin N → TriMap) {F G : (Fin N → ℍ) → ℂ} (h : F =ᵐ[muN N] G) :
    (fun z => extN F (actN A z)) =ᵐ[muN N] fun z => extN G (actN A z) := by
  filter_upwards [(qmp_foldN A).ae h] with z hz
  show _ * F (foldN A z) = _ * G (foldN A z)
  rw [hz]

theorem memLp_pull (A : Fin N → TriMap) {F : (Fin N → ℍ) → ℂ} (hF : MemLp F 2 (muN N)) :
    MemLp (fun z => extN F (actN A z)) 2 (muN N) ∧
      eLpNorm (fun z => extN F (actN A z)) 2 (muN N) ≤
        ((∏ k, mult (A k) : ℝ≥0) : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm F 2 (muN N) := by
  have hs : Measurable fun z : Fin N → ℍ => ∏ k, sgT (actN A z k) :=
    Finset.measurable_fun_prod _ fun k _ => measurable_sgT.comp ((measurable_act (A k)).comp (measurable_pi_apply k))
  have hm : AEStronglyMeasurable (fun z => F (foldN A z)) (muN N) := hF.1.comp_quasiMeasurePreserving (qmp_foldN A)
  have h1 : eLpNorm (fun z => F (foldN A z)) 2 (muN N) ≤
      ((∏ k, mult (A k) : ℝ≥0) : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm F 2 (muN N) := by
    have e := eLpNorm_map_measure (p := 2) (hF.1.mono_ac (qmp_foldN A).2) (measurable_foldN A).aemeasurable
    refine (le_of_eq e.symm).trans ((eLpNorm_mono_measure F (map_foldN_le A)).trans ?_)
    exact eLpNorm_smul_measure_le ((∏ k, mult (A k) : ℝ≥0) : ℝ≥0∞) F 2 (muN N)
  have h2 : eLpNorm (fun z => extN F (actN A z)) 2 (muN N) ≤ eLpNorm (fun z => F (foldN A z)) 2 (muN N) := by
    refine eLpNorm_mono fun z => ?_
    show ‖(∏ k, sgT (actN A z k)) * F (foldN A z)‖ ≤ _
    rw [norm_mul, norm_prod]
    refine mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => norm_sgT_le _)
  refine ⟨⟨hs.aestronglyMeasurable.mul hm, (h2.trans h1).trans_lt ?_⟩, h2.trans h1⟩
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by simp) ENNReal.coe_ne_top) hF.2

/-- **The states moved by one upper-triangular map at each point**: the odd extension composed with the maps, on the
table. -/
def pull (A : Fin N → TriMap) : HN N →L[ℂ] HN N :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun F => (memLp_pull A (Lp.memLp F)).1.toLp _
      map_add' := fun F G => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [extN_act_ae A (Lp.coeFn_add F G)] with z hz
        rw [hz]
        simp only [extN, Pi.add_apply]
        ring
      map_smul' := fun c F => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [extN_act_ae A (Lp.coeFn_smul c F)] with z hz
        rw [hz]
        simp only [extN, Pi.smul_apply, smul_eq_mul]
        ring }
    ⟨((((∏ k, mult (A k) : ℝ≥0) : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞)).toReal).toReal), fun F => by
      show ‖(memLp_pull A (Lp.memLp F)).1.toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def, ← ENNReal.toReal_mul]
      refine ENNReal.toReal_mono ?_ (memLp_pull A (Lp.memLp F)).2
      exact ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg (by simp) ENNReal.coe_ne_top).ne (Lp.memLp F).2.ne⟩

theorem pull_ae (A : Fin N → TriMap) (F : HN N) :
    (pull A F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => extN F (actN A z) := (memLp_pull A (Lp.memLp F)).1.coeFn_toLp

/-- The operator on a representative of the state. -/
theorem pull_ae_of (A : Fin N → TriMap) {F : HN N} {G : (Fin N → ℍ) → ℂ} (h : (F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] G) :
    (pull A F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => extN G (actN A z) := (pull_ae A F).trans (extN_act_ae A h)

variable (p : ℕ) [hp : Fact p.Prime]

/-- The entries of the `k`-th map of `T_p`: `p z` for `k = p`, `(z + k)/p` for `k < p`. -/
def hmap (k : ℕ) : TriMap := if k = p then (pp p, 1, 0) else (1, pp p, (k : ℤ))

theorem act_hmap (k : ℕ) (z : ℍ) : (hmap p k).act z = rgen p k z := by
  rw [hmap, rgen]
  split_ifs
  · exact (up_eq p z).symm
  · exact (down_eq p k z).symm

/-- **The Hecke operator `T_p` at the point `i`, on the state space.** -/
def heckeOne (i : Fin N) : HN N →L[ℂ] HN N :=
  ∑ k ∈ Finset.range (p + 1), pull (Function.update (fun _ => (1, 1, 0)) i (hmap p k))

/-- **The diagonal Hecke operator on the state space**: the sum over the maps of `T_p`, each applied to all the points at
once, of the odd extension, restricted to the table. -/
def heckeAll : HN N →L[ℂ] HN N := ∑ k ∈ Finset.range (p + 1), pull fun _ => hmap p k

theorem actN_one_update (i : Fin N) (A : TriMap) (z : Fin N → ℍ) :
    actN (Function.update (fun _ => (1, 1, 0)) i A) z = Function.update z i (A.act (z i)) := by
  funext k
  by_cases hk : k = i
  · subst hk; simp [actN]
  · simp only [actN, Function.update_of_ne hk]; exact act_one _

theorem sum_ae {ι : Type*} (s : Finset ι) (A : ι → HN N →L[ℂ] HN N) (F : HN N) {g : ι → (Fin N → ℍ) → ℂ}
    (h : ∀ k, (A k F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] g k) :
    ((∑ k ∈ s, A k) F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => ∑ k ∈ s, g k z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℂ 2 _
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply]
    filter_upwards [Lp.coeFn_add (A a F) ((∑ k ∈ s, A k) F), h a, ih] with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]

theorem heckeOne_ae (i : Fin N) (F : HN N) {G : (Fin N → ℍ) → ℂ} (h : (F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] G) :
    (heckeOne p i F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] heckeH i p (extN G) := by
  refine (sum_ae _ _ F fun k => pull_ae_of _ h).trans (ae_of_all _ fun z => ?_)
  simp only [heckeH, heckeOp_eq_sum, actN_one_update, act_hmap]

theorem heckeDiag_eq_sum (G : (Fin N → ℍ) → ℂ) (z : Fin N → ℍ) :
    heckeDiag p G z = ∑ k ∈ Finset.range (p + 1), G fun j => rgen p k (z j) := by
  rw [Finset.sum_range_succ, heckeDiag, add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [rgen, if_neg (Finset.mem_range.1 hk).ne]
  · simp only [rgen, if_true]

theorem heckeAll_ae (F : HN N) {G : (Fin N → ℍ) → ℂ} (h : (F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] G) :
    (heckeAll p F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] heckeDiag p (extN G) := by
  refine (sum_ae _ _ F fun k => pull_ae_of _ h).trans (ae_of_all _ fun z => ?_)
  have e : ∀ k, (actN (fun _ : Fin N => hmap p k) z) = fun j => rgen p k (z j) := fun k =>
    funext fun j => act_hmap p k (z j)
  simp only [heckeDiag_eq_sum, e]

/-- **On a product `heckeOne` is the tree's Hecke operator `Hop p` on one factor.** -/
theorem heckeOne_prodVec (i : Fin N) (f : Fin N → H) :
    heckeOne p i (prodVec f) = prodVec (Function.update f i (Hop p (f i))) := by
  refine Lp.ext ?_
  have h2 : ∀ k, (Function.update f i (Hop p (f i)) k : ℍ → ℂ) =ᵐ[muT]
      Function.update (fun k => E (f k)) i (heckeOp p (E (f i))) k := fun k => by
    by_cases hk : k = i
    · subst hk; simp only [Function.update_self]; exact Hop_ae p (f k)
    · simp only [Function.update_of_ne hk]; exact coe_ae_E (f k)
  filter_upwards [heckeOne_ae p i (prodVec f) (prodVec_ae f), prodVec_ae_of _ h2, ae_mem_tile N] with z h3 h4 h5
  rw [h3, h4, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, heckeH, mul_comm]
  have e : (fun w => extN (fun z : Fin N → ℍ => ∏ k, (f k : ℍ → ℂ) (z k)) (Function.update z i w)) =
      fun w => (∏ k ∈ Finset.univ.erase i, Function.update (fun k => E (f k)) i (heckeOp p (E (f i))) k (z k)) *
        E (f i) w := by
    funext w
    rw [extN_prod (fun k => (f k : ℍ → ℂ)), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk), Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rfl
  rw [e, heckeOp_smul]

/-- **The products of waves are eigenvectors of the Hecke operators at each point.** -/
theorem heckeOne_waveBasis {κ : Type*} (T : WaveSystem κ) (i : Fin N) (J : Fin N → κ) :
    heckeOne p i (T.waveBasis N J) = T.lam (J i) p • T.waveBasis N J := by
  have h1 : Hop p (T.b (J i)) = T.lam (J i) p • T.b (J i) := by
    refine Lp.ext ?_
    have h2 : E (T.b (J i)) =ᵐ[volume] fun z => T.ψ (J i) z := E_ae (T.wave (J i)).oddW (T.rep (J i))
    filter_upwards [Hop_ae p (T.b (J i)), ae_restrict_of_ae (heckeOp_ae p h2), T.rep (J i),
      Lp.coeFn_smul (T.lam (J i) p) (T.b (J i))] with z a b c d
    rw [a, b, d, Pi.smul_apply, c, smul_eq_mul, (T.wave (J i)).heckeOp_eq p]
  rw [WaveSystem.waveBasis, prodBasis_apply, heckeOne_prodVec, h1]
  have h3 := (slot (fun k => T.b (J k)) i).map_smul (T.lam (J i) p) (T.b (J i))
  rw [slot_apply, slot_apply, Function.update_eq_self] at h3
  exact h3

end RH.GravityLaw.ManyPoints
