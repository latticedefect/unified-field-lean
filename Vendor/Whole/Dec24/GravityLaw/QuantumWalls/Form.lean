import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.Fold
import Vendor.Whole.Dec24.GravityLaw.QuantumWalls.Abstract
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# The energy space of the operator with the real potential

A wave of finite energy is a vector `(u, y ∂ₓu, y ∂_y u, √q u)` of four functions in `L²` of the half-plane, with weak derivatives
(`WeakGrad`): the form domain `dom q` of `hypLap + 1 + q` in the sector odd under the relabellings. Nothing is asked at a wall.
`wave q f` is the solution of `(hypLap + 1 + q) u = f`: the projection of `(f, 0, 0, 0)` on `dom q` (`wave_weak`).
`lim η` is the space of waves that are zero beyond the walls, with the constant potential `η`.

On the proof path: `dom (pot c s + η)` is the space of the quantum constraint on the slice `s`; the limit `s → ∞` is `lim η`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.QuantumWalls

open MeasureTheory Set Filter Topology UpperHalfPlane Submodule
open RH.GravityLaw.BianchiNine RH.BilliardBound
open scoped ComplexConjugate ENNReal

/-- `L²` of the whole half-plane. -/
abbrev L2 : Type := Lp ℂ 2 (volume : Measure ℍ)

/-- Four functions in `L²`: a wave, the two components of its gradient, and its potential part. -/
abbrev Q4 : Type := PiLp 2 fun _ : Fin 4 => L2

/-! ## 1. Test functions and weak derivatives -/

/-- A `C¹` function of compact support in the open upper half-plane. -/
structure IsTest (A : ℂ → ℂ) : Prop where
  smooth : ContDiff ℝ 1 A
  compact : HasCompactSupport A
  inside : tsupport A ⊆ upper

theorem compact_coe {K : Set ℂ} (hK : IsCompact K) (h : K ⊆ upper) : IsCompact ((↑) ⁻¹' K : Set ℍ) :=
  (isEmbedding_coe.isInducing.isCompact_preimage_iff fun z hz => ⟨⟨z, h hz⟩, rfl⟩).2 hK

theorem compactSupport_coe {B : ℂ → ℂ} (hB : HasCompactSupport B) (h : tsupport B ⊆ upper) :
    HasCompactSupport fun z : ℍ => B z :=
  HasCompactSupport.intro (compact_coe hB h) fun z hz => image_eq_zero_of_notMem_tsupport (f := B) hz

theorem continuous_im' : Continuous fun z : ℍ => ((z.im : ℝ) : ℂ) := Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im

theorem IsTest.fderiv_cont {A : ℂ → ℂ} (hA : IsTest A) (v : ℂ) : Continuous fun z : ℍ => fderiv ℝ A z v :=
  ((hA.smooth.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp UpperHalfPlane.continuous_coe

theorem IsTest.fderiv_supp {A : ℂ → ℂ} (hA : IsTest A) (v : ℂ) : HasCompactSupport fun z : ℍ => fderiv ℝ A z v := by
  refine compactSupport_coe (B := fun z => fderiv ℝ A z v) ?_ ?_
  · exact (hA.compact.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L v) rfl
  · refine (closure_mono fun z hz => ?_).trans ((tsupport_fderiv_subset ℝ (f := A)).trans hA.inside)
    intro h0
    exact hz (show fderiv ℝ A z v = 0 by rw [h0]; rfl)

/-- `y A`, and `y² ∂A`, as functions on the half-plane. -/
theorem IsTest.cont_im {A : ℂ → ℂ} (hA : IsTest A) : Continuous fun z : ℍ => (z.im : ℂ) * A z :=
  continuous_im'.mul (hA.smooth.continuous.comp UpperHalfPlane.continuous_coe)

theorem IsTest.supp_im {A : ℂ → ℂ} (hA : IsTest A) : HasCompactSupport fun z : ℍ => (z.im : ℂ) * A z :=
  (compactSupport_coe hA.compact hA.inside).mul_left

theorem IsTest.cont_d {A : ℂ → ℂ} (hA : IsTest A) (v : ℂ) : Continuous fun z : ℍ => (z.im : ℂ) ^ 2 * fderiv ℝ A z v :=
  (continuous_im'.pow 2).mul (hA.fderiv_cont v)

theorem IsTest.supp_d {A : ℂ → ℂ} (hA : IsTest A) (v : ℂ) : HasCompactSupport fun z : ℍ => (z.im : ℂ) ^ 2 * fderiv ℝ A z v :=
  (hA.fderiv_supp v).mul_left

/-- `g₁ = y ∂ₓu` and `g₂ = y ∂_y u` in the weak sense. -/
def WeakGrad (u g₁ g₂ : ℍ → ℂ) : Prop := ∀ A : ℂ → ℂ, IsTest A →
  (∫ z : ℍ, g₁ z * ((z.im : ℂ) * A z) = -∫ z : ℍ, u z * ((z.im : ℂ) ^ 2 * fderiv ℝ A z 1)) ∧
    ∫ z : ℍ, g₂ z * ((z.im : ℂ) * A z) = -∫ z : ℍ, u z * ((z.im : ℂ) ^ 2 * fderiv ℝ A z Complex.I)

theorem memLp_cs {h : ℍ → ℂ} (hc : Continuous h) (hs : HasCompactSupport h) : MemLp h 2 (volume : Measure ℍ) :=
  hc.memLp_of_hasCompactSupport hs

/-- Integration against a continuous function of compact support. -/
def pair (h : ℍ → ℂ) (hc : Continuous h) (hs : HasCompactSupport h) : L2 →L[ℂ] ℂ :=
  innerSL ℂ ((memLp_cs (Complex.continuous_conj.comp hc) (hs.comp_left (map_zero _))).toLp _)

theorem pair_apply (h : ℍ → ℂ) (hc : Continuous h) (hs : HasCompactSupport h) (u : L2) : pair h hc hs u = ∫ z, u z * h z := by
  rw [pair, innerSL_apply_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_cs (Complex.continuous_conj.comp hc) (hs.comp_left (map_zero _))).coeFn_toLp] with z hz
  rw [hz, RCLike.inner_apply]
  simp

/-! ## 2. The spaces -/

/-- The `i`-th function. -/
def pr (i : Fin 4) : Q4 →L[ℂ] L2 :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => L2) i).comp
    (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin 4 => L2).toContinuousLinearMap

theorem pr_apply (i : Fin 4) (U : Q4) : pr i U = U i := rfl

/-- Composition with an element of the reflection group. -/
def compW (g : W) : L2 →L[ℂ] L2 :=
  (Lp.compMeasurePreservingₗᵢ ℂ (fun z : ℍ => g • z) (measurePreserving_smul g volume)).toContinuousLinearMap

theorem compW_ae (g : W) (u : L2) : compW g u =ᵐ[volume] fun z => u (g • z) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_smul g volume)

/-- Weak derivatives, as a closed condition. -/
def gradK (A : ℂ → ℂ) (hA : IsTest A) (k : Fin 4) (v : ℂ) : Q4 →L[ℂ] ℂ :=
  (pair _ hA.cont_im hA.supp_im).comp (pr k) + (pair _ (hA.cont_d v) (hA.supp_d v)).comp (pr 0)

/-- The waves of finite energy that are odd under the relabellings, without a potential part. -/
def base : Submodule ℂ Q4 :=
  (⨅ A : {A : ℂ → ℂ // IsTest A}, (gradK A.1 A.2 1 1).ker ⊓ (gradK A.1 A.2 2 Complex.I).ker) ⊓
    ⨅ g : {g : W // (g : Equiv.Perm ℍ) ∈ relabelGroup}, ((compW g.1).comp (pr 0) - (chi g.1 : ℂ) • pr 0).ker

theorem mem_base (U : Q4) : U ∈ base ↔ WeakGrad (U 0) (U 1) (U 2) ∧ RelOdd (U 0) := by
  have a1 : ∀ (A : ℂ → ℂ) (hA : IsTest A) (k : Fin 4) (v : ℂ), gradK A hA k v U = 0 ↔
      ∫ z : ℍ, U k z * ((z.im : ℂ) * A z) = -∫ z : ℍ, U 0 z * ((z.im : ℂ) ^ 2 * fderiv ℝ A z v) := fun A hA k v => by
    show pair _ hA.cont_im hA.supp_im (U k) + pair _ (hA.cont_d v) (hA.supp_d v) (U 0) = 0 ↔ _
    rw [pair_apply, pair_apply, add_eq_zero_iff_eq_neg]
  have a2 : ∀ g : W, ((compW g).comp (pr 0) - (chi g : ℂ) • pr 0) U = 0 ↔
      (fun z => U 0 (g • z)) =ᵐ[volume] fun z => (chi g : ℂ) * U 0 z := fun g => by
    show compW g (U 0) - (chi g : ℂ) • U 0 = 0 ↔ _
    rw [sub_eq_zero, Lp.ext_iff]
    have h1 := compW_ae g (U 0)
    have h2 := Lp.coeFn_smul (chi g : ℂ) (U 0)
    constructor
    · intro h
      filter_upwards [h, h1, h2] with z a b c
      rw [← b, a, c]; rfl
    · intro h
      filter_upwards [h, h1, h2] with z a b c
      rw [b, a, c]; rfl
  rw [base, Submodule.mem_inf]
  simp only [Submodule.mem_iInf, Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun A hA => ⟨(a1 A hA 1 1).1 (h1 ⟨A, hA⟩).1, (a1 A hA 2 Complex.I).1 (h1 ⟨A, hA⟩).2⟩,
      fun g hg => (a2 g).1 (h2 ⟨g, hg⟩)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun A => ⟨(a1 A.1 A.2 1 1).2 (h1 A.1 A.2).1, (a1 A.1 A.2 2 Complex.I).2 (h1 A.1 A.2).2⟩,
      fun g => (a2 g.1).2 (h2 g.1 g.2)⟩

theorem isClosed_base : IsClosed (base : Set Q4) := by
  rw [base, coe_inf, coe_iInf, coe_iInf]
  refine (isClosed_iInter fun A => ?_).inter (isClosed_iInter fun g => ContinuousLinearMap.isClosed_ker _)
  exact (ContinuousLinearMap.isClosed_ker _).inter (ContinuousLinearMap.isClosed_ker _)

/-- The `i`-th function is `m` times the `j`-th. -/
def mulG (i j : Fin 4) (m : ℍ → ℂ) : Submodule ℂ Q4 where
  carrier := {U | (U i : ℍ → ℂ) =ᵐ[volume] fun z => m z * U j z}
  add_mem' := by
    intro U V hU hV
    show ((U i + V i : L2) : ℍ → ℂ) =ᵐ[volume] fun z => m z * (U j + V j : L2) z
    filter_upwards [hU, hV, Lp.coeFn_add (U i) (V i), Lp.coeFn_add (U j) (V j)] with z a b c d
    rw [c, d, Pi.add_apply, Pi.add_apply, a, b]; ring
  zero_mem' := by
    show ((0 : L2) : ℍ → ℂ) =ᵐ[volume] fun z => m z * (0 : L2) z
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℍ)] with z a
    rw [a]; simp
  smul_mem' := by
    intro c U hU
    show ((c • U i : L2) : ℍ → ℂ) =ᵐ[volume] fun z => m z * (c • U j : L2) z
    filter_upwards [hU, Lp.coeFn_smul c (U i), Lp.coeFn_smul c (U j)] with z a b d
    rw [b, d, Pi.smul_apply, Pi.smul_apply, a, smul_eq_mul, smul_eq_mul]; ring

theorem mem_mulG {i j : Fin 4} {m : ℍ → ℂ} {U : Q4} : U ∈ mulG i j m ↔ (U i : ℍ → ℂ) =ᵐ[volume] fun z => m z * U j z := Iff.rfl

theorem exists_ae_subseq {u : ℕ → L2} {v : L2} (h : Tendsto u atTop (𝓝 v)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ z, Tendsto (fun i => u (ns i) z) atTop (𝓝 (v z)) :=
  (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae

theorem isClosed_mulG (i j : Fin 4) (m : ℍ → ℂ) : IsClosed (mulG i j m : Set Q4) := by
  refine isSeqClosed_iff_isClosed.1 fun U V hU hV => ?_
  have h1 : Tendsto (fun n => U n i) atTop (𝓝 (V i)) := ((pr i).continuous.tendsto V).comp hV
  have h2 : Tendsto (fun n => U n j) atTop (𝓝 (V j)) := ((pr j).continuous.tendsto V).comp hV
  obtain ⟨ns, hns, h3⟩ := exists_ae_subseq h1
  obtain ⟨ms, hms, h4⟩ := exists_ae_subseq (h2.comp hns.tendsto_atTop)
  have h5 : ∀ᵐ z, ∀ n, U n i z = m z * U n j z := ae_all_iff.2 fun n => hU n
  show (V i : ℍ → ℂ) =ᵐ[volume] fun z => m z * V j z
  filter_upwards [h3, h4, h5] with z a b c
  refine tendsto_nhds_unique (a.comp hms.tendsto_atTop) ?_
  refine (b.const_mul (m z)).congr fun k => ?_
  exact (c _).symm

/-- **The form domain of `hypLap + 1 + q`** on the whole half-plane, in the sector odd under the relabellings of the axes. -/
def dom (q : ℍ → ℝ) : Submodule ℂ Q4 := base ⊓ mulG 3 0 fun z => ((√(q z) : ℝ) : ℂ)

/-- The waves of finite energy that are zero beyond the walls, with the constant potential `η`. -/
def lim (η : ℝ) : Submodule ℂ Q4 := (base ⊓ mulG 0 0 (bigTable.indicator 1)) ⊓ mulG 3 0 fun _ => ((√η : ℝ) : ℂ)

theorem isClosed_dom (q : ℍ → ℝ) : IsClosed (dom q : Set Q4) := by
  rw [dom, coe_inf]; exact isClosed_base.inter (isClosed_mulG _ _ _)

theorem isClosed_lim (η : ℝ) : IsClosed (lim η : Set Q4) := by
  rw [lim, coe_inf, coe_inf]; exact (isClosed_base.inter (isClosed_mulG _ _ _)).inter (isClosed_mulG _ _ _)

instance (q : ℍ → ℝ) : CompleteSpace (dom q) := (isClosed_dom q).completeSpace_coe

instance (η : ℝ) : CompleteSpace (lim η) := (isClosed_lim η).completeSpace_coe

/-! ## 3. The solution of the equation -/

/-- The vector `(f, 0, 0, 0)`. -/
def emb (f : L2) : Q4 := WithLp.toLp 2 ![f, 0, 0, 0]

theorem inner_Q4 (U V : Q4) : inner ℂ U V = inner ℂ (U 0) (V 0) + inner ℂ (U 1) (V 1) + inner ℂ (U 2) (V 2) + inner ℂ (U 3) (V 3) := by
  rw [PiLp.inner_apply, Fin.sum_univ_four]

theorem inner_emb (U : Q4) (f : L2) : inner ℂ U (emb f) = inner ℂ (U 0) f := by
  rw [inner_Q4]
  show inner ℂ (U 0) f + inner ℂ (U 1) (0 : L2) + inner ℂ (U 2) (0 : L2) + inner ℂ (U 3) (0 : L2) = _
  simp

/-- The solution with its gradient. -/
def waveQ (q : ℍ → ℝ) (f : L2) : Q4 := (dom q).starProjection (emb f)

/-- **The solution of `(hypLap + 1 + q) u = f`** on the whole half-plane. -/
def wave (q : ℍ → ℝ) (f : L2) : L2 := waveQ q f 0

theorem waveQ_mem (q : ℍ → ℝ) (f : L2) : waveQ q f ∈ dom q := starProjection_apply_mem _ _

/-- **The equation in the energy space**: `⟨∇v, ∇u⟩ + ⟨v, u⟩ + ⟨√q v, √q u⟩ = ⟨v, f⟩` for every wave `v` of finite energy. -/
theorem wave_weak (q : ℍ → ℝ) (f : L2) {V : Q4} (hV : V ∈ dom q) : inner ℂ (V 0) (wave q f) + inner ℂ (V 1) (waveQ q f 1) +
    inner ℂ (V 2) (waveQ q f 2) + inner ℂ (V 3) (waveQ q f 3) = inner ℂ (V 0) f := by
  have h := inner_starProjection_of_mem (fun _ : Unit => dom q) () (emb f) hV
  rw [inner_emb, inner_Q4] at h
  exact h

/-- It is the only wave of finite energy that solves it. -/
theorem wave_unique (q : ℍ → ℝ) (f : L2) {U : Q4} (hU : U ∈ dom q) (h : ∀ V ∈ dom q, inner ℂ V U = inner ℂ (V 0) f) :
    U = waveQ q f := by
  have hd : U - waveQ q f ∈ dom q := (dom q).sub_mem hU (waveQ_mem q f)
  have h1 := h _ hd
  have h2 := inner_starProjection_of_mem (fun _ : Unit => dom q) () (emb f) hd
  rw [inner_emb] at h2
  have h3 : inner ℂ (U - waveQ q f) (U - waveQ q f) = 0 := by
    rw [inner_sub_right, h1]
    exact sub_eq_zero.2 h2.symm
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h3)

theorem norm_waveQ_le (q : ℍ → ℝ) (f : L2) : ‖waveQ q f‖ ≤ ‖emb f‖ :=
  norm_starProjection_apply_le _ _

end RH.GravityLaw.QuantumWalls
