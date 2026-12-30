import Vendor.Whole.Dec29.HeckeUnfolded.Cosets

/-!
# The diagonal Hecke operators act on the core of the unfolded lattice

`heckeDiag p` of `ManyPoints/Symmetry.lean` applies the same map of `T_p` to every point and sums over the `p + 1` maps. The tree has that it commutes
with the coupled differential expression (`hamH_heckeDiag`) and keeps the sign rule of the common relabellings (`heckeDiag_odd`). Here:

* `DD_mapN`: the hyperbolic derivative at one point commutes with the maps, `y_i ∂_v (G ∘ α_k) = (y_i ∂_v G) ∘ α_k`, because `α_k` is `ζ ↦ c ζ + b` with
  `c > 0` real. `DD_heckeDiag`: so it commutes with `heckeDiag p`.
* **`isCoreU_hecke`**: `heckeDiag p` carries the core `IsCoreU` of `UnfoldedLattice.lean` to itself. The support stays compact up to common
  relabellings because `α_k⁻¹ g = h α_{k'}` (`invN_smul`).
* `heckeC p`: the linear map on `CoreU`.

Used by name: `RH.GravityLaw.ManyPoints.{heckeDiag, heckeDiag_odd, heckeDiag_eq_sum}`, `RH.GravityLaw.UnfoldedLattice.{IsCoreU, CoreU, DD}`.

On the proof path: the Hecke operators on the states of the unfolded lattice (`Operator.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- As in `UnfoldedLattice.lean`.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.HeckeUnfolded

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.UnfoldedLattice

open scoped Topology ENNReal MatrixGroups

variable (p : ℕ) [hp : Fact p.Prime] {M : ℕ}

/-! ## 1. The maps are `ζ ↦ c ζ + b` -/

/-- The factor of the `k`-th map: `p` or `1/p`. -/
def cf (k : ℕ) : ℝ := if k = p then p else (p : ℝ)⁻¹

/-- Its shift: `0` or `k/p`. -/
def bf (k : ℕ) : ℝ := if k = p then 0 else k / p

theorem coe_rgen (k : ℕ) (z : ℍ) : ((rgen p k z : ℍ) : ℂ) = (cf p k : ℂ) * z + bf p k := by
  rw [rgen, cf, bf]
  split_ifs with h
  · rw [RH.HeckeTau.coe_up]; simp
  · rw [RH.HeckeTau.coe_down]; push_cast; ring

theorem im_rgen (k : ℕ) (z : ℍ) : (rgen p k z).im = cf p k * z.im := by
  have h := congrArg Complex.im (coe_rgen p k z)
  simpa using h

/-- The `k`-th map on `M` complex numbers. -/
def affN (k : ℕ) (ζ : Fin M → ℂ) : Fin M → ℂ := fun i => (cf p k : ℂ) * ζ i + bf p k

theorem affN_cz (k : ℕ) (z : Fin M → ℍ) : affN p k (cz z) = cz (mapN p k z) := funext fun i => (coe_rgen p k (z i)).symm

theorem affN_mem (k : ℕ) {ζ : Fin M → ℂ} (h : ζ ∈ upN M) : affN p k ζ ∈ upN M := by
  obtain ⟨z, rfl⟩ := upN_cases h
  rw [affN_cz]; exact cz_mem _

theorem contDiff_affN (k : ℕ) : ContDiff ℝ 2 (affN p k : (Fin M → ℂ) → Fin M → ℂ) :=
  contDiff_pi.2 fun i => (contDiff_const.mul (contDiff_apply ℝ ℂ i)).add contDiff_const

theorem exN_mapN (k : ℕ) (G : (Fin M → ℍ) → ℂ) {ζ : Fin M → ℂ} (h : ζ ∈ upN M) :
    exN (fun z => G (mapN p k z)) ζ = exN G (affN p k ζ) := by
  obtain ⟨z, rfl⟩ := upN_cases h
  rw [affN_cz, exN_cz, exN_cz]

theorem c2_mapN (k : ℕ) {G : (Fin M → ℍ) → ℂ} (h : C2N G) : C2N fun z => G (mapN p k z) :=
  (ContDiffOn.comp h (contDiff_affN p k).contDiffOn fun _ hζ => affN_mem p k hζ).congr fun _ hζ => exN_mapN p k G hζ

/-- **The hyperbolic derivative at a point commutes with the maps of `T_p`.** -/
theorem DD_mapN (k : ℕ) {G : (Fin M → ℍ) → ℂ} (h : C1N G) (v : ℂ) (i : Fin M) (z : Fin M → ℍ) :
    DD v i (fun z => G (mapN p k z)) z = DD v i G (mapN p k z) := by
  have h1 : HasFDerivAt (affN p k : (Fin M → ℂ) → Fin M → ℂ) ((cf p k) • ContinuousLinearMap.id ℝ (Fin M → ℂ)) (cz z) := by
    have h0 : HasFDerivAt (fun ζ : Fin M → ℂ => (cf p k) • ζ + fun _ => (bf p k : ℂ)) ((cf p k) • ContinuousLinearMap.id ℝ (Fin M → ℂ)) (cz z) :=
      ((hasFDerivAt_id (cz z)).const_smul (cf p k)).add_const _
    refine h0.congr_of_eventuallyEq (Eventually.of_forall fun ζ => funext fun i => ?_)
    simp [affN]
  have h2 := h.diffAt (mapN p k z)
  rw [← affN_cz] at h2
  have h3 := h2.comp (cz z) h1
  have h4 : exN (fun z => G (mapN p k z)) =ᶠ[𝓝 (cz z)] exN G ∘ affN p k := by
    filter_upwards [isOpen_upN.mem_nhds (cz_mem z)] with ζ hζ using exN_mapN p k G hζ
  have him : ((mapN p k z i).im : ℝ) = cf p k * (z i).im := im_rgen p k (z i)
  rw [DD, DD, h4.fderiv_eq, h3.fderiv, affN_cz, him]
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply, map_smul, Complex.real_smul]
  push_cast
  ring

theorem DD_sum {ι : Type*} (s : Finset ι) {G : ι → (Fin M → ℍ) → ℂ} (h : ∀ k, C1N (G k)) (v : ℂ) (i : Fin M) (z : Fin M → ℍ) :
    DD v i (fun z => ∑ k ∈ s, G k z) z = ∑ k ∈ s, DD v i (G k) z := by
  have h1 : HasFDerivAt (exN fun z => ∑ k ∈ s, G k z) _ (cz z) := HasFDerivAt.fun_sum fun k (_ : k ∈ s) => (h k).diffAt z
  rw [DD, h1.fderiv, sum_apply, Finset.mul_sum]
  rfl

/-! ## 2. The diagonal Hecke operator -/

theorem heckeDiag_mapN (G : (Fin M → ℍ) → ℂ) (z : Fin M → ℍ) :
    heckeDiag p G z = ∑ k ∈ Finset.range (p + 1), G (mapN p k z) := heckeDiag_eq_sum p G z

theorem c2_hecke {G : (Fin M → ℍ) → ℂ} (h : C2N G) : C2N (heckeDiag p G) := by
  have h1 : ContDiffOn ℝ 2 (fun ζ => ∑ k ∈ Finset.range (p + 1), exN (fun z => G (mapN p k z)) ζ) (upN M) :=
    ContDiffOn.sum fun k _ => c2_mapN p k h
  exact h1.congr fun ζ _ => heckeDiag_mapN p G _

/-- **The hyperbolic derivatives commute with the diagonal Hecke operators.** -/
theorem DD_heckeDiag {G : (Fin M → ℍ) → ℂ} (h : C2N G) (v : ℂ) (i : Fin M) (z : Fin M → ℍ) :
    DD v i (heckeDiag p G) z = ∑ k ∈ Finset.range (p + 1), DD v i G (mapN p k z) := by
  rw [show heckeDiag p G = fun z => ∑ k ∈ Finset.range (p + 1), G (mapN p k z) from funext (heckeDiag_mapN p G),
    DD_sum _ fun k => (c2_mapN p k h).c1]
  exact Finset.sum_congr rfl fun k _ => DD_mapN p k h.c1 v i z

/-- The maps do not change the distances of the points. -/
theorem gap_mapN (k : ℕ) (i : Fin M) (z : Fin M → ℍ) : gap i (mapN p k z) = gap i z :=
  (isSym_rgen p k).dist_eq _ _

/-- **The diagonal Hecke operators carry the core of the unfolded lattice to itself.** -/
theorem isCoreU_hecke {G : (Fin M → ℍ) → ℂ} (h : IsCoreU G) : IsCoreU (heckeDiag p G) := by
  obtain ⟨K, hK, h1⟩ := h.cpt
  refine ⟨c2_hecke p h.smooth, heckeDiag_odd h.odd, ⋃ k : Fin (p + 1), mapN p k '' K,
    isCompact_iUnion fun k => hK.image (continuous_mapN (fin_mem p k)), fun z hz => ?_⟩
  rw [heckeDiag_mapN] at hz
  obtain ⟨k, hk, hkz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz
  obtain ⟨g, hg⟩ := h1 _ hkz
  have h2 := invN_smul ⟨k, Finset.mem_range.1 hk⟩ g⁻¹ (g • mapN p k z)
  rw [inv_smul_smul, invN_mapN hk] at h2
  refine ⟨(reidx p (⟨k, Finset.mem_range.1 hk⟩, g⁻¹)).2⁻¹, mem_iUnion.2 ⟨(reidx p (⟨k, Finset.mem_range.1 hk⟩, g⁻¹)).1, _, hg, ?_⟩⟩
  rw [eq_inv_smul_iff]
  exact h2.symm

/-- **The diagonal Hecke operator on the core.** -/
def heckeC (M : ℕ) : CoreU M →ₗ[ℂ] CoreU M where
  toFun F := ⟨heckeDiag p F.1, isCoreU_hecke p F.2⟩
  map_add' F G := Subtype.ext (funext fun z => by
    show heckeDiag p (F.1 + G.1) z = heckeDiag p F.1 z + heckeDiag p G.1 z
    simp only [heckeDiag_mapN, Pi.add_apply, Finset.sum_add_distrib])
  map_smul' c F := Subtype.ext (funext fun z => by
    show heckeDiag p (c • F.1) z = c • heckeDiag p F.1 z
    simp only [heckeDiag_mapN, Pi.smul_apply, Finset.smul_sum])

theorem heckeC_coe (F : CoreU M) : (heckeC p M F).1 = heckeDiag p F.1 := rfl

end RH.HeckeUnfolded
