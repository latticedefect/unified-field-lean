import Vendor.Whole.Dec29.HeckeUnfolded.Core
import Vendor.Whole.Dec24.GravityLaw.UnfoldedFlow

/-!
# The Hecke operators on the states of the unfolded lattice commute with its Hamiltonian

`HU N` are the states of the lattice of `N + 1` points of `ℍ` up to one common relabelling, `hamU N ε` its self-adjoint Hamiltonian
(`UnfoldedLattice.lean`). Here the Hecke operator `T_p`, the same map of `T_p` applied to all the points and summed over the `p + 1` maps, is an operator
on these states, for every prime `p`:

* `heckeU p N`: a bounded operator, `norm_heckeU_le`: `‖T_p x‖ ≤ (p + 1) ‖x‖`. **`heckeU_ae`**: on a state given by a square-integrable function `F` of the
  configurations with the sign rule it is `heckeDiag p F` of the tree. `exists_rep`: every state is given by such an `F`.
* **`heckeU_symm`**: it is symmetric, `⟪T_p x, y⟫ = ⟪x, T_p y⟫`.
* `heckeQ p N ε`: the same operator on the form domain at every coupling `ε`, with the same bound; `embU_heckeQ`, `heckeQ_symm`.
* **`heckeU_commutes`**: `T_p` carries the domain of `hamU N ε` to itself and commutes with `hamU N ε` there, at every coupling `ε ≥ 0`, for every number of
  points and every prime.

On the table lattice every point is folded into the table by itself, and the operators there are others. For two or more points the diagonal one, `heckeAll p`
(`heckeDiag p` of the extension that is odd in each point), commutes with the Hamiltonian at no coupling, zero included
(`RH.GravityLaw.ManyPoints.heckeAll_never_commutes`); `T_p` at one point commutes at coupling zero (`heckeOne_commutes_zero`) and at no positive coupling
(`heckeOne_not_commutes`).

Used by name: `RH.GravityLaw.ManyPoints.hamH_heckeDiag` (the identity of the differential expressions), `RH.GravityLaw.UnfoldedLattice.{hamU, hamU_core,
dense_stU, inner_grU, inner_toQU, IsCoreU.gden_inv}`, `RH.GravityLaw.UnfoldedFlow.dense_toQU`.

On the proof path: the analogue on the unfolded lattice, with one map at all the points, of the quantum step that `HoleCover.lean` names; the evolution and the
covers are in `Flow.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- As in `UnfoldedLattice.lean`.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.HeckeUnfolded

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.UnfoldedLattice
  RH.GravityLaw.UnfoldedFlow

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate

variable (p : ℕ) [hp : Fact p.Prime] {M N : ℕ}

/-! ## 1. Squares -/

/-- The square of a sum of `n` terms is at most `n` times the sum of the squares. -/
theorem enorm_sum_sq_le (s : Finset ℕ) (a : ℕ → ℂ) : ‖∑ k ∈ s, a k‖ₑ ^ 2 ≤ (s.card : ℝ≥0∞) * ∑ k ∈ s, ‖a k‖ₑ ^ 2 := by
  have h1 : ‖∑ k ∈ s, a k‖₊ ^ 2 ≤ (s.card : ℝ≥0) * ∑ k ∈ s, ‖a k‖₊ ^ 2 :=
    (pow_le_pow_left₀ zero_le (nnnorm_sum_le s a) 2).trans sq_sum_le_card_mul_sum_sq
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h1

theorem eLpNorm_sq {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) : eLpNorm f 2 μ ^ 2 = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) two_ne_zero
  have e2 : ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  simp only [e2, ENNReal.rpow_natCast] at h
  exact_mod_cast h

/-- The square of the norm of a state is the integral of the square. -/
theorem norm_sq_eq {x : HU N} {f : (Fin (N + 1) → ℍ) → ℂ} (h : (x : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] f) :
    ENNReal.ofReal (‖x‖ ^ 2) = ∫⁻ z, ‖f z‖ₑ ^ 2 ∂muU N := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def, eLpNorm_congr_ae h, eLpNorm_sq]

/-- **The bound of the cosets**, for several functions at once whose squares add up to an invariant function. -/
theorem sum_bound {ι : Type*} [Fintype ι] (j : Fin M) {Φ : ι → (Fin M → ℍ) → ℂ} (hm : ∀ c, Measurable (Φ c))
    (hinv : ∀ (g : W) (z : Fin M → ℍ), ∑ c, ‖Φ c (g • z)‖ₑ ^ 2 = ∑ c, ‖Φ c z‖ₑ ^ 2) :
    ∑ c, ∫⁻ z, ‖∑ k ∈ Finset.range (p + 1), Φ c (mapN p k z)‖ₑ ^ 2 ∂muG j ≤ ((p : ℝ≥0∞) + 1) ^ 2 * ∑ c, ∫⁻ z, ‖Φ c z‖ₑ ^ 2 ∂muG j := by
  have hm1 : ∀ c, Measurable fun z => ‖Φ c z‖ₑ ^ 2 := fun c => (hm c).enorm.pow_const 2
  have hm2 : ∀ c, ∀ k ∈ Finset.range (p + 1), Measurable fun z => ‖Φ c (mapN p k z)‖ₑ ^ 2 := fun c k hk =>
    (hm1 c).comp (continuous_mapN hk).measurable
  have h1 := lintegral_mapN (p := p) j (f := fun z => ∑ c, ‖Φ c z‖ₑ ^ 2) (Finset.measurable_sum _ fun c _ => hm1 c) hinv
  rw [lintegral_finsetSum _ fun c _ => hm1 c] at h1
  calc ∑ c, ∫⁻ z, ‖∑ k ∈ Finset.range (p + 1), Φ c (mapN p k z)‖ₑ ^ 2 ∂muG j
      ≤ ∑ c, ((p : ℝ≥0∞) + 1) * ∑ k ∈ Finset.range (p + 1), ∫⁻ z, ‖Φ c (mapN p k z)‖ₑ ^ 2 ∂muG j := by
        refine Finset.sum_le_sum fun c _ => ?_
        rw [← lintegral_finsetSum' _ fun k hk => (hm2 c k hk).aemeasurable,
          ← lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum _ fun k hk => (hm2 c k hk).aemeasurable)]
        refine lintegral_mono fun z => ?_
        have := enorm_sum_sq_le (Finset.range (p + 1)) fun k => Φ c (mapN p k z)
        rw [Finset.card_range] at this
        exact_mod_cast this
    _ = ((p : ℝ≥0∞) + 1) * ∑ k ∈ Finset.range (p + 1), ∫⁻ z, ∑ c, ‖Φ c (mapN p k z)‖ₑ ^ 2 ∂muG j := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun k hk => (lintegral_finsetSum _ fun c _ => hm2 c k hk).symm
    _ = _ := by rw [h1, sq, mul_assoc]

/-! ## 2. The states as functions with the sign rule -/

/-- A function of the configurations that gives a state: measurable, with the sign rule of the common relabellings, square-integrable in the gauge. -/
structure IsSt (N : ℕ) (F : (Fin (N + 1) → ℍ) → ℂ) : Prop where
  meas : Measurable F
  odd : DiagOdd F
  mem : MemLp F 2 (muU N)

theorem enorm_diag {F : (Fin M → ℍ) → ℂ} (h : DiagOdd F) (g : W) (z : Fin M → ℍ) : ‖F (g • z)‖ₑ = ‖F z‖ₑ := by
  have h1 : F (g • z) = (chi g : ℂ) * F z := h g z
  rw [h1, enorm_mul, ← ofReal_norm (chi g : ℂ), norm_chi, ENNReal.ofReal_one, one_mul]

theorem measurable_heckeDiag {F : (Fin M → ℍ) → ℂ} (h : Measurable F) : Measurable (heckeDiag p F) := by
  rw [show heckeDiag p F = fun z => ∑ k ∈ Finset.range (p + 1), F (mapN p k z) from funext (heckeDiag_mapN p F)]
  exact Finset.measurable_fun_sum _ fun k hk => h.comp (continuous_mapN hk).measurable

theorem lintegral_hecke_le {F : (Fin M → ℍ) → ℂ} (hm : Measurable F) (ho : DiagOdd F) (j : Fin M) :
    ∫⁻ z, ‖heckeDiag p F z‖ₑ ^ 2 ∂muG j ≤ ((p : ℝ≥0∞) + 1) ^ 2 * ∫⁻ z, ‖F z‖ₑ ^ 2 ∂muG j := by
  have h := sum_bound p j (ι := Unit) (Φ := fun _ => F) (fun _ => hm) fun g z => by simp only [enorm_diag ho]
  simpa only [Finset.univ_unique, Finset.sum_singleton, ← heckeDiag_mapN] using h

/-- **`heckeDiag p` in the norm of the states**: at most `p + 1`. -/
theorem eLpNorm_hecke_le {F : (Fin (N + 1) → ℍ) → ℂ} (hm : Measurable F) (ho : DiagOdd F) :
    eLpNorm (heckeDiag p F) 2 (muU N) ≤ ((p : ℝ≥0∞) + 1) * eLpNorm F 2 (muU N) := by
  have h := lintegral_hecke_le p hm ho 0
  rw [← eLpNorm_sq, ← eLpNorm_sq, ← mul_pow] at h
  exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 h

variable {p} in
theorem IsSt.hecke {F : (Fin (N + 1) → ℍ) → ℂ} (h : IsSt N F) : IsSt N (heckeDiag p F) :=
  ⟨measurable_heckeDiag p h.meas, heckeDiag_odd h.odd, (measurable_heckeDiag p h.meas).aestronglyMeasurable,
    (eLpNorm_hecke_le p h.meas h.odd).trans_lt (ENNReal.mul_lt_top (by finiteness) h.mem.2)⟩

theorem IsSt.sub {F G : (Fin (N + 1) → ℍ) → ℂ} (hF : IsSt N F) (hG : IsSt N G) : IsSt N (F - G) :=
  ⟨hF.meas.sub hG.meas, fun g z => by
    show F _ - G _ = _ * (F z - G z)
    rw [hF.odd, hG.odd]; ring, hF.mem.sub hG.mem⟩

theorem isSt_core (F : CoreU (N + 1)) : IsSt N F.1 :=
  ⟨(IsCoreU.smooth F.2).c1.continuous.measurable, IsCoreU.odd F.2, IsCoreU.memc F.2 0 0 (Sum.inl none)⟩

/-- The differential expression of a function of the core gives a state. -/
theorem isSt_hamH (ε : ℝ) (F : CoreU (N + 1)) : IsSt N (hamH ε F.1) := by
  have hF : IsCoreU F.1 := F.2
  refine ⟨(continuous_hamH hF.smooth ε).measurable, fun g z => ?_, hF.memH ε 0⟩
  show hamH ε F.1 (g • z) = _
  rw [hamH, hamH, show coupling (g • z) = coupling z from coupling_smul g z, show F.1 (g • z) = (chi g : ℂ) * F.1 z from hF.odd g z,
    Finset.sum_congr rfl fun i _ => hF.lapH_odd g i z, ← Finset.mul_sum]
  ring

/-- **Every state is given by a function with the sign rule.** -/
theorem exists_rep (x : HU N) : ∃ F, IsSt N F ∧ (x : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] F := by
  have hD : MeasurableSet (gset (0 : Fin (N + 1))) := (isOpen_gset 0).measurableSet
  have hx : Measurable (x : (Fin (N + 1) → ℍ) → ℂ) := (Lp.stronglyMeasurable x).measurable
  let f : W → (Fin (N + 1) → ℍ) → ℂ := fun g z => (gset 0).indicator (fun w => (chi g : ℂ) * x w) (g • z)
  let F : (Fin (N + 1) → ℍ) → ℂ := fun z => ∑' g : W, f g z
  have hF : Measurable F := Measurable.tsum fun g => ((measurable_const.mul hx).indicator hD).comp (measurable_const_smul g)
  have ho : DiagOdd F := fun h z => by
    show ∑' g : W, f g (h • z) = (chi h : ℂ) * ∑' g : W, f g z
    rw [← (Equiv.mulRight h).tsum_eq fun g => f g z, ← tsum_mul_left]
    refine tsum_congr fun g => ?_
    show (gset 0).indicator _ (g • h • z) = (chi h : ℂ) * (gset 0).indicator _ ((g * h) • z)
    rw [mul_smul]
    by_cases hg : g • h • z ∈ gset 0
    · rw [indicator_of_mem hg, indicator_of_mem hg]
      show (chi g : ℂ) * x (g • h • z) = (chi h : ℂ) * ((chi (g * h) : ℂ) * x (g • h • z))
      rw [chi_mul]
      push_cast
      linear_combination (-(chi g : ℂ) * x (g • h • z)) * chi_sq' h
    · rw [indicator_of_notMem hg, indicator_of_notMem hg, mul_zero]
  have he : (x : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] F := by
    filter_upwards [ae_restrict_mem hD] with z hz
    show x z = ∑' g : W, f g z
    rw [tsum_eq_single 1 fun g hg => indicator_of_notMem (fun h => hg (smul_mem_gset hz h)) _]
    show x z = (gset 0).indicator _ ((1 : W) • z)
    rw [one_smul, indicator_of_mem hz, chi_one]; simp
  exact ⟨F, ⟨hF, ho, (memLp_congr_ae he).1 (Lp.memLp x)⟩, he⟩

/-! ## 3. The operator on the states -/

theorem norm_stU_hecke (F : CoreU (N + 1)) : ‖stU (heckeC p (N + 1) F)‖ ≤ ((p : ℝ) + 1) * ‖stU F‖ := by
  have hF := isSt_core F
  have h := lintegral_hecke_le p hF.meas hF.odd 0
  rw [← heckeC_coe, ← norm_sq_eq (stU_ae _), ← norm_sq_eq (stU_ae _)] at h
  have e : ((p : ℝ≥0∞) + 1) ^ 2 = ENNReal.ofReal (((p : ℝ) + 1) ^ 2) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [e, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_pow] at h
  exact le_of_sq_le_sq h (by positivity)

/-- **The Hecke operator `T_p` on the states of the unfolded lattice** of `N + 1` points: the extension of `heckeDiag p` from the core. -/
def heckeU (N : ℕ) : HU N →L[ℂ] HU N := (stU ∘ₗ heckeC p (N + 1)).extendOfNorm stU

theorem heckeU_stU (F : CoreU (N + 1)) : heckeU p N (stU F) = stU (heckeC p (N + 1) F) :=
  LinearMap.extendOfNorm_eq (f := stU ∘ₗ heckeC p (N + 1)) (e := stU) dense_stU ⟨_, norm_stU_hecke p⟩ F

/-- **It is bounded by `p + 1`**, the number of the covers. -/
theorem norm_heckeU_le (x : HU N) : ‖heckeU p N x‖ ≤ ((p : ℝ) + 1) * ‖x‖ :=
  LinearMap.norm_extendOfNorm_apply_le (f := stU ∘ₗ heckeC p (N + 1)) (e := stU) dense_stU _ (norm_stU_hecke p) x

/-- **On every state it is `heckeDiag p`**: `T_p F(z) = ∑_k F(α_k z_0, …, α_k z_N)`. -/
theorem heckeU_ae {x : HU N} {F : (Fin (N + 1) → ℍ) → ℂ} (hF : IsSt N F) (h : (x : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] F) :
    (heckeU p N x : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] heckeDiag p F := by
  have hT : IsSt N (heckeDiag p F) := hF.hecke
  have hy : heckeU p N x = hT.mem.toLp (p := 2) (heckeDiag p F) := by
    refine eq_of_forall_dist_le fun δ hδ => ?_
    obtain ⟨_, ⟨G, rfl⟩, hG⟩ := Metric.mem_closure_iff.1 (dense_stU (N := N) x) (δ / (2 * ((p : ℝ) + 1))) (by positivity)
    have hS := hF.sub (isSt_core G)
    have e1 : ((x - stU G : HU N) : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] F - G.1 := by
      filter_upwards [Lp.coeFn_sub x (stU G), h, stU_ae G] with z a b c
      rw [a, Pi.sub_apply, b, c]; rfl
    have e2 : ((hT.mem.toLp (p := 2) (heckeDiag p F) - stU (heckeC p (N + 1) G) : HU N) : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N]
        heckeDiag p (F - G.1) := by
      filter_upwards [Lp.coeFn_sub (hT.mem.toLp (p := 2) (heckeDiag p F)) (stU (heckeC p (N + 1) G)), hT.mem.coeFn_toLp (p := 2),
        stU_ae (heckeC p (N + 1) G)] with z a b c
      rw [a, Pi.sub_apply, b, c, heckeC_coe]
      simp only [heckeDiag_mapN, Pi.sub_apply, Finset.sum_sub_distrib]
    have h3 : ‖hT.mem.toLp (p := 2) (heckeDiag p F) - stU (heckeC p (N + 1) G)‖ ≤ ((p : ℝ) + 1) * ‖x - stU G‖ := by
      have h4 := lintegral_hecke_le p hS.meas hS.odd 0
      rw [← norm_sq_eq e2, ← norm_sq_eq e1] at h4
      have e : ((p : ℝ≥0∞) + 1) ^ 2 = ENNReal.ofReal (((p : ℝ) + 1) ^ 2) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      rw [e, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_pow] at h4
      exact le_of_sq_le_sq h4 (by positivity)
    have h5 : ‖heckeU p N x - stU (heckeC p (N + 1) G)‖ ≤ ((p : ℝ) + 1) * ‖x - stU G‖ := by
      rw [← heckeU_stU, ← map_sub]; exact norm_heckeU_le p _
    rw [dist_eq_norm] at hG
    have h6 : ((p : ℝ) + 1) * ‖x - stU G‖ ≤ δ / 2 := by
      have := mul_le_mul_of_nonneg_left hG.le (show (0 : ℝ) ≤ (p : ℝ) + 1 by positivity)
      refine this.trans (le_of_eq ?_)
      field_simp
    calc dist (heckeU p N x) (hT.mem.toLp (p := 2) (heckeDiag p F))
        ≤ dist (heckeU p N x) (stU (heckeC p (N + 1) G)) + dist (hT.mem.toLp (p := 2) (heckeDiag p F)) (stU (heckeC p (N + 1) G)) :=
          dist_triangle_right _ _ _
      _ ≤ δ := by rw [dist_eq_norm, dist_eq_norm]; linarith
  rw [hy]
  exact hT.mem.coeFn_toLp

/-! ## 4. It is symmetric -/

/-- Polarisation of the identity of the cosets. -/
theorem inner_of_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (s : Finset ℕ) (a b : ℕ → H) (f k : H)
    (h : ∀ c : ℂ, ∑ i ∈ s, ‖a i + c • k‖ ^ 2 = ∑ i ∈ s, ‖f + c • b i‖ ^ 2) : ⟪∑ i ∈ s, a i, k⟫_ℂ = ⟪f, ∑ i ∈ s, b i⟫_ℂ := by
  have e : ∀ (u v : H) (c : ℂ), ‖u + c • v‖ ^ 2 - ‖u + (-c) • v‖ ^ 2 = 4 * (c * ⟪u, v⟫_ℂ).re := fun u v c => by
    have h1 := @norm_add_sq ℂ H _ _ _ u (c • v)
    have h2 := @norm_add_sq ℂ H _ _ _ u ((-c) • v)
    have h3 : (-c) • v = -(c • v) := neg_smul c v
    rw [h1, h2, h3, norm_neg, inner_neg_right, inner_smul_right, map_neg]
    simp only [RCLike.re_to_complex]
    ring
  have h1 : ∀ c : ℂ, (c * ⟪∑ i ∈ s, a i, k⟫_ℂ).re = (c * ⟪f, ∑ i ∈ s, b i⟫_ℂ).re := fun c => by
    have h2 : ∑ i ∈ s, (4 * (c * ⟪a i, k⟫_ℂ).re) = ∑ i ∈ s, (4 * (c * ⟪f, b i⟫_ℂ).re) := by
      simp only [← e, Finset.sum_sub_distrib, h]
    rw [← Finset.mul_sum, ← Finset.mul_sum] at h2
    rw [sum_inner, inner_sum, Finset.mul_sum, Finset.mul_sum, Complex.re_sum, Complex.re_sum]
    linarith
  refine Complex.ext ?_ ?_
  · simpa using h1 1
  · have := h1 Complex.I
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at this
    linarith

/-- A function with the sign rule after one map of `T_p` is square-integrable. -/
theorem IsSt.mem_mapN {F : (Fin (N + 1) → ℍ) → ℂ} (h : IsSt N F) {k : ℕ} (hk : k ∈ Finset.range (p + 1)) :
    MemLp (fun z => F (mapN p k z)) 2 (muU N) := by
  refine ⟨(h.meas.comp (continuous_mapN hk).measurable).aestronglyMeasurable, ?_⟩
  have h1 := lintegral_mapN (p := p) (0 : Fin (N + 1)) (f := fun z => ‖F z‖ₑ ^ 2) (h.meas.enorm.pow_const 2) fun g z => by rw [enorm_diag h.odd]
  have h2 : ∫⁻ z, ‖F (mapN p k z)‖ₑ ^ 2 ∂muU N ≤ ((p : ℝ≥0∞) + 1) * ∫⁻ z, ‖F z‖ₑ ^ 2 ∂muU N :=
    (Finset.single_le_sum (f := fun k => ∫⁻ z, ‖F (mapN p k z)‖ₑ ^ 2 ∂muU N) (fun _ _ => zero_le) hk).trans h1.le
  rw [← eLpNorm_sq, ← eLpNorm_sq] at h2
  have h3 : ((p : ℝ≥0∞) + 1) * eLpNorm F 2 (muU N) ^ 2 < ⊤ := ENNReal.mul_lt_top (by finiteness) (ENNReal.pow_lt_top h.mem.2)
  exact (ENNReal.pow_lt_top_iff.1 (h2.trans_lt h3)).resolve_right two_ne_zero

/-- **`T_p` is symmetric on the states of the unfolded lattice.** -/
theorem heckeU_symm (x y : HU N) : ⟪heckeU p N x, y⟫_ℂ = ⟪x, heckeU p N y⟫_ℂ := by
  obtain ⟨F, hF, hx⟩ := exists_rep x
  obtain ⟨K, hK, hy⟩ := exists_rep y
  classical
  let a : ℕ → HU N := fun k => if hk : k ∈ Finset.range (p + 1) then (hF.mem_mapN p hk).toLp _ else 0
  let b : ℕ → HU N := fun k => if hk : k ∈ Finset.range (p + 1) then (hK.mem_mapN p hk).toLp _ else 0
  have ha : ∀ k ∈ Finset.range (p + 1), (a k : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] fun z => F (mapN p k z) := fun k hk => by
    simp only [a, dif_pos hk]; exact (hF.mem_mapN p hk).coeFn_toLp
  have hb : ∀ k ∈ Finset.range (p + 1), (b k : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] fun z => K (mapN p k z) := fun k hk => by
    simp only [b, dif_pos hk]; exact (hK.mem_mapN p hk).coeFn_toLp
  have hsum : ∀ (c : ℕ → HU N) (G : (Fin (N + 1) → ℍ) → ℂ) (w : HU N), IsSt N G → ((w : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] G) →
      (∀ k ∈ Finset.range (p + 1), (c k : (Fin (N + 1) → ℍ) → ℂ) =ᵐ[muU N] fun z => G (mapN p k z)) →
        heckeU p N w = ∑ k ∈ Finset.range (p + 1), c k := fun c G w hG hw hc => by
    refine Lp.ext ((heckeU_ae p hG hw).trans ?_)
    have h1 : ∀ᵐ z ∂muU N, ∀ k ∈ Finset.range (p + 1), c k z = G (mapN p k z) := (Finset.eventually_all _).2 hc
    filter_upwards [Lp.coeFn_finsetSum (Finset.range (p + 1)) c, h1] with z h2 h3
    rw [h2, Finset.sum_apply, heckeDiag_mapN]
    exact (Finset.sum_congr rfl h3).symm
  rw [hsum a F x hF hx ha, hsum b K y hK hy hb]
  refine inner_of_sq _ a b x y fun c => ?_
  have h := coset_lintegral (p := p) (0 : Fin (N + 1)) (Θ := fun w z => ‖F w + c * K z‖ₑ ^ 2)
    (((hF.meas.comp measurable_fst).add (measurable_const.mul (hK.meas.comp measurable_snd))).enorm.pow_const 2) fun g h w z hgh => by
      have e1 : F (g • w) = (chi g : ℂ) * F w := hF.odd g w
      have e2 : K (h • z) = (chi g : ℂ) * K z := by rw [hgh]; exact hK.odd h z
      rw [e1, e2, show (chi g : ℂ) * F w + c * ((chi g : ℂ) * K z) = (chi g : ℂ) * (F w + c * K z) by ring, enorm_mul,
        ← ofReal_norm (chi g : ℂ), norm_chi, ENNReal.ofReal_one, one_mul]
  have e1 : ∀ k ∈ Finset.range (p + 1), ∫⁻ z, ‖F (mapN p k z) + c * K z‖ₑ ^ 2 ∂muU N = ENNReal.ofReal (‖a k + c • y‖ ^ 2) := fun k hk => by
    refine (norm_sq_eq ?_).symm
    filter_upwards [Lp.coeFn_add (a k) (c • y), Lp.coeFn_smul c y, ha k hk, hy] with z h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  have e2 : ∀ k ∈ Finset.range (p + 1), ∫⁻ z, ‖F z + c * K (mapN p k z)‖ₑ ^ 2 ∂muU N = ENNReal.ofReal (‖x + c • b k‖ ^ 2) := fun k hk => by
    refine (norm_sq_eq ?_).symm
    filter_upwards [Lp.coeFn_add x (c • b k), Lp.coeFn_smul c (b k), hb k hk, hx] with z h1 h2 h3 h4
    rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, smul_eq_mul]
  rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2, ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity,
    ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).1 h

/-- **`T_p` and the differential expression**: `T_p (H F) = H (T_p F)` as states, from `hamH_heckeDiag`. -/
theorem heckeU_hvU (ε : ℝ) (F : CoreU (N + 1)) : heckeU p N (hvU ε F) = hvU ε (heckeC p (N + 1) F) := by
  refine Lp.ext ((heckeU_ae p (isSt_hamH ε F) (hvU_ae ε F)).trans (EventuallyEq.trans (ae_of_all _ fun z => ?_) (hvU_ae ε _).symm))
  exact (hamH_heckeDiag p ε (IsCoreU.smooth F.2) z).symm

/-! ## 5. The form domain -/

theorem compU_hecke (ε : ℝ) {G : (Fin M → ℍ) → ℂ} (h : C2N G) (c : CompU M) (z : Fin M → ℍ) :
    compU ε (heckeDiag p G) c z = ∑ k ∈ Finset.range (p + 1), compU ε G c (mapN p k z) := by
  rcases c with (_ | ⟨i, b⟩) | i
  · exact heckeDiag_mapN p G z
  · exact DD_heckeDiag p h _ i z
  · show _ * heckeDiag p G z = ∑ k ∈ Finset.range (p + 1), ((√ε * gap i (mapN p k z) : ℝ) : ℂ) * G (mapN p k z)
    simp only [gap_mapN, heckeDiag_mapN, Finset.mul_sum]

theorem measurable_compU (ε : ℝ) {G : (Fin M → ℍ) → ℂ} (h : C2N G) (c : CompU M) : Measurable (compU ε G c) := by
  rcases c with (_ | ⟨i, b⟩) | i
  · exact h.c1.continuous.measurable
  · exact (h.c1.continuous_DD _ _).measurable
  · exact ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_gap i))).mul h.c1.continuous).measurable

/-- The density of the norm of the form domain is invariant under the common relabellings. -/
theorem compU_inv (ε : ℝ) {G : (Fin M → ℍ) → ℂ} (h : IsCoreU G) (g : W) (z : Fin M → ℍ) :
    ∑ c, ‖compU ε G c (g • z)‖ₑ ^ 2 = ∑ c, ‖compU ε G c z‖ₑ ^ 2 := by
  have key : ∀ i, ‖DD 1 i G (g • z)‖ₑ ^ 2 + ‖DD Complex.I i G (g • z)‖ₑ ^ 2 = ‖DD 1 i G z‖ₑ ^ 2 + ‖DD Complex.I i G z‖ₑ ^ 2 := fun i => by
    have h1 := congrArg ENNReal.ofReal (h.gden_inv g i z)
    simp only [gden] at h1
    rwa [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm, ofReal_norm] at h1
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, compU, dir, if_true, Bool.false_eq_true, if_false, key]
  congr 1
  · rw [enorm_diag h.odd]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [enorm_mul, enorm_mul, enorm_diag h.odd, show gap i (g • z) = gap i z from gap_smul g i z]

theorem norm_toQU_sq (ε : ℝ) (F : CoreU (N + 1)) : ENNReal.ofReal (‖toQU ε F‖ ^ 2) = ∑ c, ∫⁻ z, ‖compU ε F.1 c z‖ₑ ^ 2 ∂muU N := by
  rw [Submodule.coe_norm, PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  exact Finset.sum_congr rfl fun c _ => norm_sq_eq (cvU_ae ε c F)

/-- **`T_p` is bounded by `p + 1` in the norm of the form domain**, at every coupling. -/
theorem norm_toQU_hecke (ε : ℝ) (F : CoreU (N + 1)) : ‖toQU ε (heckeC p (N + 1) F)‖ ≤ ((p : ℝ) + 1) * ‖toQU ε F‖ := by
  have hF : IsCoreU F.1 := F.2
  have h := sum_bound p (0 : Fin (N + 1)) (Φ := compU ε F.1) (measurable_compU ε hF.smooth) (compU_inv ε hF)
  simp only [← compU_hecke p ε hF.smooth] at h
  rw [← heckeC_coe, ← norm_toQU_sq, ← norm_toQU_sq] at h
  have e : ((p : ℝ≥0∞) + 1) ^ 2 = ENNReal.ofReal (((p : ℝ) + 1) ^ 2) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [e, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity), ← mul_pow] at h
  exact le_of_sq_le_sq h (by positivity)

/-- **The Hecke operator on the form domain** at the coupling `ε`. -/
def heckeQ (N : ℕ) (ε : ℝ) : QU N ε →L[ℂ] QU N ε := (toQU ε ∘ₗ heckeC p (N + 1)).extendOfNorm (toQU ε)

theorem heckeQ_toQU (ε : ℝ) (F : CoreU (N + 1)) : heckeQ p N ε (toQU ε F) = toQU ε (heckeC p (N + 1) F) :=
  LinearMap.extendOfNorm_eq (f := toQU ε ∘ₗ heckeC p (N + 1)) (e := toQU ε) (dense_toQU ε) ⟨_, norm_toQU_hecke p ε⟩ F

theorem norm_heckeQ_le (ε : ℝ) (u : QU N ε) : ‖heckeQ p N ε u‖ ≤ ((p : ℝ) + 1) * ‖u‖ :=
  LinearMap.norm_extendOfNorm_apply_le (f := toQU ε ∘ₗ heckeC p (N + 1)) (e := toQU ε) (dense_toQU ε) _ (norm_toQU_hecke p ε) u

/-- It is the operator on the states. -/
theorem embU_heckeQ (ε : ℝ) (u : QU N ε) : embU N ε (heckeQ p N ε u) = heckeU p N (embU N ε u) :=
  (dense_toQU (N := N) ε).induction (P := fun u => embU N ε (heckeQ p N ε u) = heckeU p N (embU N ε u))
    (by rintro _ ⟨F, rfl⟩; rw [heckeQ_toQU, embU_toQU, embU_toQU, heckeU_stU])
    (isClosed_eq ((embU N ε).continuous.comp (heckeQ p N ε).continuous) ((heckeU p N).continuous.comp (embU N ε).continuous)) u

/-- **It is symmetric for the form of `1 + hamU`.** -/
theorem heckeQ_symm {ε : ℝ} (hε : 0 ≤ ε) (u v : QU N ε) : ⟪heckeQ p N ε u, v⟫_ℂ = ⟪u, heckeQ p N ε v⟫_ℂ := by
  refine (dense_toQU (N := N) ε).induction (P := fun v => ⟪heckeQ p N ε u, v⟫_ℂ = ⟪u, heckeQ p N ε v⟫_ℂ) ?_
    (isClosed_eq (f := fun v : QU N ε => ⟪heckeQ p N ε u, v⟫_ℂ) (g := fun v => ⟪u, heckeQ p N ε v⟫_ℂ)
      (innerSL ℂ (heckeQ p N ε u)).continuous ((innerSL ℂ u).continuous.comp (heckeQ p N ε).continuous)) v
  rintro _ ⟨F, rfl⟩
  rw [inner_toQU hε, embU_heckeQ, heckeU_symm, map_add, heckeU_stU, heckeU_hvU, heckeQ_toQU, inner_toQU hε]

/-! ## 6. It commutes with the Hamiltonian -/

/-- **The Hecke operators commute with the Hamiltonian of the unfolded lattice**, at every coupling `ε ≥ 0`, for every number of points and every
prime: `T_p` carries the domain of `hamU N ε` to itself, and `hamU (T_p x) = T_p (hamU x)` there. -/
theorem heckeU_commutes {ε : ℝ} (hε : 0 ≤ ε) (x : (hamU N ε).domain) :
    ∃ h : heckeU p N x ∈ (hamU N ε).domain, hamU N ε ⟨heckeU p N x, h⟩ = heckeU p N (hamU N ε x) := by
  obtain ⟨u, hu, h⟩ := (mem_op_iff (formU N ε) le_rfl (x : HU N) (hamU N ε x)).1 ⟨x.2, rfl⟩
  have hu' : embU N ε u = x := hu
  refine (mem_op_iff (formU N ε) le_rfl _ _).2 ⟨heckeQ p N ε u, ?_, fun v => ?_⟩
  · show embU N ε (heckeQ p N ε u) = _
    rw [embU_heckeQ, hu']
  · have h1 : ⟪heckeQ p N ε v, u⟫_ℂ - ⟪embU N ε (heckeQ p N ε v), embU N ε u⟫_ℂ = ⟪embU N ε (heckeQ p N ε v), hamU N ε x⟫_ℂ := h _
    show ⟪v, heckeQ p N ε u⟫_ℂ - ⟪embU N ε v, embU N ε (heckeQ p N ε u)⟫_ℂ = ⟪embU N ε v, heckeU p N (hamU N ε x)⟫_ℂ
    rw [embU_heckeQ, heckeU_symm, heckeU_symm, heckeQ_symm p hε, ← embU_heckeQ] at h1
    exact h1

end RH.HeckeUnfolded

#print axioms RH.HeckeUnfolded.heckeU_commutes
