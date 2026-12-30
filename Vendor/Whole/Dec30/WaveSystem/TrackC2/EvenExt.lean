import Vendor.Whole.Dec21.BilliardBound.Compact

/-!
# The even sector of the table: even extension, smoothing operator, symmetry

Track C2 of the wave system (plan `dag/plans/2026-12-30_wave_system.md`, layer L2a, step 1).

## Found table (tree hits, read before any Lean; Track C2 as a whole)

| file | name | statement | how used |
|---|---|---|---|
| `Vendor/Whole/Dec21/BilliardBound/ReflectionGroup.lean` | `tile`, `W`, `chi`, `W_cases`, `exists_W_SL`, `exists_W_J`, `eq_one_of_mem_tile`, `isFundamentalDomain_tile` | the table `0 < x < ½`, `|z| > 1` is a fundamental domain of `W = GL₂(ℤ)/±1` | by name, here |
| `Vendor/Whole/Dec21/BilliardBound/Fold.lean` | `fold_integral`, `schur`, `local_sq`, `measurePreserving_diag` | folding and Schur's bound for `W`-invariant kernels | by name, here |
| `Vendor/Whole/Dec21/BilliardBound/Fold.lean` | `ext`, `Odd`, `ext_odd`, `measurable_ext`, `Odd.ae_eq` | the odd extension (character `χ`) | template for `extE` (trivial character) |
| `Vendor/Whole/Dec21/BilliardBound/Operator.lean` | `H`, `eLpNorm_sq`, `op_congr`, `Phi0_inv`, `enorm_op_le`, `memLp_of_sq`, `measurable_B`, `mul_le_sq_add`, `inner_eq` | `L²(tile)`, the kernel and its bounds | by name, here |
| `Vendor/Whole/Dec21/BilliardBound/Operator.lean` | `E`, `psi`, `op_odd`, `bound_tile`, `Kop`, `pair_symm`, `Kop_symm` | odd smoothing operator | template for `EE`, `psiE`, `op_even`, `bound_tileE`, `KopE`, `KopE_symm` |
| `Vendor/Whole/Dec21/BilliardBound/Kernel.lean` | `uu`, `uu_smul`, `uu_symm`, `Cut`, `kernel_mass`, `hb_cut`, `b1_cut` | point-pair kernels | by name, here |
| `Vendor/Whole/Dec21/BilliardBound/Smoothing.lean`, `KernelCalculus.lean` | `op`, `LocInt`, `op_contDiffOn`, `px_op`, `py_op`, `Phi0`, `good_Phi0`, `Phi0_symm`, `px_Phi0_le`, `py_Phi0_le` | smoothing and its derivatives | by name, here |
| `Vendor/Whole/Dec21/BilliardBound/Compact.lean`, `Gradient.lean` | `coe_eq`, `lintegral_tile_grad`, `cusp`, `compact_gram`, `Pop_near` | energy on the tile, Gram compactness | `coe_eq`, `lintegral_tile_grad` here; the others not used (step 4 not done) |
| `Vendor/Whole/Dec21/BilliardBound/Table.lean`, `Green.lean` | `table`, `mem_table_x`, `mem_table_y`, `px`, `py`, `pxx`, `pyy`, `hasDerivAt_px`, `hasDerivAt_py`, `px_eq`, `py_eq`, `trunc`, `integral_trunc_x`, `integral_trunc_y`, `integrableOn_trunc`, `strip_subset` | coordinates of the table and slice-wise Green | `GreenNeumann.lean`, `MaassSelberg.lean` |
| `Vendor/Whole/Dec21/BilliardBound/Parts.lean`, `Vendor/Whole/Dec24/GravityLaw/WaveBasis/Laplacian.lean` | `integral_halfPlane`, `RH.GravityLaw.WaveBasis.integral_tile` | `∫_tile G dμ = ∫_table G(x+iy) y⁻² dx dy` | `MaassSelberg.lean` |
| `Vendor/Whole/Dec22/HartnollAdelic/EisensteinTheta.lean` | `latQ`, `latTheta`, `latPair`, `eisStar` | `E*(z,s) = Λ_{Θ_z}(s)/2`, `Θ_z(t) = ∑ e^{−πt|mz+n|²/y}` | `Invariance.lean`: `E*` is `W`-invariant by reindexing `ℤ²` |
| `Vendor/Whole/Dec30/WaveSystem/EisensteinLine.lean` | `eisCont`, `completedZeta_ne_zero_of_one_le_re` | `E = E*/Λ(2s)`; `Λ(w) ≠ 0` on `Re w ≥ 1` | the realising series |
| `Vendor/Whole/Dec30/WaveSystem/TrackA/ConstantTerm.lean` | `integral_eisStar_div_eq`, `pt`, `coe_pt` | `∫₀¹ E(x+iy,s) dx = y^s + φ(s) y^{1−s}` | constant term of `E` |
| `Vendor/Whole/Dec30/WaveSystem/TrackA/CuspDecay.lean` | `cusp_bound_eis` | `‖E − y^s − φ y^{1−s}‖ ≤ C √y e^{−2πy}/‖Λ(2s)‖`, `y ≥ 1` | cusp decay, `L²` |
| `Vendor/Whole/Dec30/WaveSystem/TrackA/JointContinuity.lean` | `continuous_eisStar_left` | `z ↦ E*(z,s)` continuous | measurability |
| `Vendor/Whole/Dec30/WaveSystem/TrackC1/EveryS.lean` | `lap1_eisCont`, `contDiffOn_eisStar` | `ΔE = s(1−s)E`; `E` smooth in `z` | the eigen-equation |
| `Vendor/Whole/Dec24/GravityLaw/ManyPoints/Moebius.lean` | `lap1` | `lap1 φ z = hypLap (φ ∘ ofComplex) z` | the eigen-equation's form |
| `Definitions/Def_RH_Triangle_Scattering.lean` | `hypLap`, `phi` | `−y²(∂ₓ²+∂ᵧ²)`, `φ = Λ(2s−1)/Λ(2s)` | |
| `Definitions/Def_RH_Rung_EisensteinRung.lean`, `Vendor/Nov07/EisensteinRung.lean` | `msKernel`, `MaassSelbergRealisation`, `ms_line_nonneg_vendored` | the target and its consumer | `MaassSelberg.lean` |
| `Vendor/Whole/Dec22/HartnollAdelic/ShimuraIntegral.lean` | `halfStrip`, `eisW`, `lintegral_tile_eisW`, `two_mul_lintegral_half` | unfolding against `E` (ENNReal) | read; route (ii) not taken |
| `Vendor/Whole/Dec25/LimitsAreArea/EisensteinPart.lean` | `incEis`, `lintegral_tile_incEis`, `EvenWave` | unfolding, even waves as a def | read; not needed |

Searched and absent anywhere in the tree (survey and this track): even extension, Neumann Green, truncation operator, `Λ^T E`,
Maass–Selberg as a theorem, the `W`-invariance of `eisStar` (no `latQ`/`latTheta`/`eisStar` reindexing lemma).

## Here (step 1 of L2a)

* `extE f`: the even automorphic function that is `f` on the tile; `ext_even`, `measurable_extE`, `EvenF.ae_eq`.
* `EE f` for `f ∈ H`, `locInt_EE`, `psiE f = op Phi0 (EE f)`, `op_even`, `psiE_even`, `psiE_smooth`.
* `bound_tileE` (Schur for even functions), `psiE_sq`, `KopE : H →L[ℂ] H`, **`KopE_symm`**, `gradE_sq`.

## What is not here

The constant-term map and its commutation with smoothing (step 2) and the compactness of `KopE²` on the cuspidal part (step 4).
Step 3, Wirtinger's inequality in its Neumann form, is `TrackC2/Wirtinger.lean`. Layer L2b (Maass–Selberg) is
`Symmetry`, `GreenNeumann`, `CuspTerms`, `Truncation`, `MSAbstract`, `CuspDerivative`, `EisWave`, `MSKernel`, `Realisation`.
-/

set_option autoImplicit false

namespace RH.WaveSystem.TrackC2

open MeasureTheory Set UpperHalfPlane Topology Filter
open RH.BilliardBound

open scoped ENNReal ComplexConjugate

/-! ## 1. The even automorphic extension -/

open Classical in
/-- The even automorphic function that is `f` on the tile. -/
noncomputable def extE (f : ℍ → ℂ) (w : ℍ) : ℂ :=
  if h : ∃ g : W, g • w ∈ tile then f (Classical.choose h • w) else 0

theorem extE_of_mem {f : ℍ → ℂ} {w : ℍ} {g : W} (h : g • w ∈ tile) : extE f w = f (g • w) := by
  have he : ∃ g : W, g • w ∈ tile := ⟨g, h⟩
  have hc : Classical.choose he • w ∈ tile := Classical.choose_spec he
  have h1 : g * (Classical.choose he)⁻¹ = 1 := by
    refine eq_one_of_mem_tile hc ?_
    rw [smul_smul, inv_mul_cancel_right]
    exact h
  have h2 : Classical.choose he = g := (mul_inv_eq_one.1 h1).symm
  unfold extE
  rw [dif_pos he, h2]

theorem extE_of_mem_tile {f : ℍ → ℂ} {w : ℍ} (h : w ∈ tile) : extE f w = f w := by
  rw [extE_of_mem (g := 1) (by rwa [one_smul]), one_smul]

theorem extE_of_not {f : ℍ → ℂ} {w : ℍ} (h : ¬∃ g : W, g • w ∈ tile) : extE f w = 0 := by
  unfold extE; rw [dif_neg h]

/-- `F(g z) = F(z)` for every element of `W`. -/
def EvenF (F : ℍ → ℂ) : Prop := ∀ (g : W) (z : ℍ), F (g • z) = F z

theorem ext_even (f : ℍ → ℂ) : EvenF (extE f) := by
  intro g z
  by_cases h : ∃ a : W, a • z ∈ tile
  · obtain ⟨a, ha⟩ := h
    have h1 : (a * g⁻¹) • g • z ∈ tile := by rwa [smul_smul, inv_mul_cancel_right]
    rw [extE_of_mem ha, extE_of_mem h1, smul_smul, inv_mul_cancel_right]
  · have h1 : ¬∃ a : W, a • g • z ∈ tile := by
      rintro ⟨a, ha⟩
      exact h ⟨a * g, by rwa [mul_smul]⟩
    rw [extE_of_not h, extE_of_not h1]

theorem EvenF.enorm {F : ℍ → ℂ} (h : EvenF F) (g : W) (z : ℍ) : ‖F (g • z)‖ₑ = ‖F z‖ₑ := by rw [h]

theorem measurable_extE {f : ℍ → ℂ} (hf : Measurable f) : Measurable (extE f) := by
  intro S hS
  have hg : ∀ g : W, MeasurableSet ((fun w : ℍ => g • w) ⁻¹' tile) := fun g =>
    (measurable_const_smul g) measurableSet_tile
  have e : extE f ⁻¹' S = (⋃ g : W, (fun w : ℍ => g • w) ⁻¹' tile ∩ (fun w => f (g • w)) ⁻¹' S) ∪
      ((⋃ g : W, (fun w : ℍ => g • w) ⁻¹' tile)ᶜ ∩ {_w | (0 : ℂ) ∈ S}) := by
    ext1 w
    by_cases h : ∃ g : W, g • w ∈ tile
    · obtain ⟨g, hw⟩ := h
      constructor
      · intro h1
        refine Or.inl (mem_iUnion.2 ⟨g, hw, ?_⟩)
        rwa [mem_preimage, ← extE_of_mem (f := f) hw]
      · rintro (h1 | h1)
        · obtain ⟨a, ha, hb⟩ := mem_iUnion.1 h1
          rwa [mem_preimage, extE_of_mem ha]
        · exact absurd (mem_iUnion.2 ⟨g, hw⟩) h1.1
    · constructor
      · intro h1
        refine Or.inr ⟨fun h2 => h (mem_iUnion.1 h2), ?_⟩
        rwa [mem_preimage, extE_of_not h] at h1
      · rintro (h1 | h1)
        · obtain ⟨a, ha, -⟩ := mem_iUnion.1 h1
          exact absurd ⟨a, ha⟩ h
        · rw [mem_preimage, extE_of_not h]
          exact h1.2
  rw [e]
  refine (MeasurableSet.iUnion fun g => (hg g).inter ?_).union
    ((MeasurableSet.iUnion hg).compl.inter (MeasurableSet.const _))
  exact (hf.comp (measurable_const_smul g)) hS

/-- Two even functions that agree almost everywhere on the tile agree almost everywhere. -/
theorem EvenF.ae_eq {F G : ℍ → ℂ} (hF : EvenF F) (hG : EvenF G) (h : F =ᵐ[volume.restrict tile] G) :
    F =ᵐ[volume] G := by
  have hz : volume {z | ¬F z = G z} = 0 := by
    refine isFundamentalDomain_tile.measure_zero_of_invariant _ (fun g => ?_) ?_
    · ext1 z
      rw [mem_smul_set_iff_inv_smul_mem, mem_ofPred_eq, mem_ofPred_eq, hF, hG]
    · have h1 := ae_iff.1 h
      rwa [Measure.restrict_apply' measurableSet_tile] at h1
  exact ae_iff.2 hz

/-! ## 2. The even extension of an element of `H` -/

/-- The even automorphic extension of an element of `H`. -/
noncomputable def EE (f : H) : ℍ → ℂ := extE f

theorem measurable_EE (f : H) : Measurable (EE f) := measurable_extE (Lp.stronglyMeasurable f).measurable

theorem even_EE (f : H) : EvenF (EE f) := ext_even _

theorem EE_tile (f : H) {z : ℍ} (hz : z ∈ tile) : EE f z = f z := extE_of_mem_tile hz

theorem sq_EE (f : H) : ∫⁻ z in tile, ‖EE f z‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
  rw [Lp.enorm_def, eLpNorm_sq]
  exact setLIntegral_congr_fun measurableSet_tile fun z hz => by simp only [EE_tile f hz]

theorem EE_ae {f : H} {G : ℍ → ℂ} (hG : EvenF G) (h : (f : ℍ → ℂ) =ᵐ[volume.restrict tile] G) :
    EE f =ᵐ[volume] G := by
  refine (even_EE f).ae_eq hG ?_
  filter_upwards [h, ae_restrict_mem measurableSet_tile] with z h1 h2
  rw [EE_tile f h2, h1]

theorem EE_add (f g : H) : EE (f + g) =ᵐ[volume] fun z => EE f z + EE g z := by
  refine EE_ae (fun a z => by rw [even_EE f, even_EE g]) ?_
  filter_upwards [Lp.coeFn_add f g, ae_restrict_mem measurableSet_tile] with z h1 h2
  rw [h1, EE_tile f h2, EE_tile g h2]; rfl

theorem EE_smul (c : ℂ) (f : H) : EE (c • f) =ᵐ[volume] fun z => c * EE f z := by
  refine EE_ae (fun a z => by rw [even_EE f]) ?_
  filter_upwards [Lp.coeFn_smul c f, ae_restrict_mem measurableSet_tile] with z h1 h2
  rw [h1, EE_tile f h2]; rfl

/-- On a compact set the integral of `|EE f|` is at most a constant times the norm of `f`. -/
theorem local_L1E {K : Set ℍ} (hK : IsCompact K) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ f : H, IntegrableOn (EE f) K volume ∧ ∫ w in K, ‖EE f w‖ ≤ c * ‖f‖ := by
  obtain ⟨N, hN⟩ := local_sq hK
  have hfin : volume K < ⊤ := hK.measure_lt_top
  set C : ℝ≥0∞ := (N : ℝ≥0∞) + volume K with hC
  have hCt : C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨ENNReal.natCast_ne_top N, hfin.ne⟩
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun f => ?_⟩
  have h1 : ∫⁻ w in K, ‖EE f w‖ₑ ^ 2 ≤ N * ‖f‖ₑ ^ 2 := by
    rw [← sq_EE f]
    exact hN _ ((measurable_EE f).enorm.pow_const 2) fun g z => by rw [(even_EE f).enorm]
  have h2 : (∫⁻ w in K, ‖EE f w‖ₑ) ≤ C * ‖f‖ₑ := by
    have hcs := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K) (p := 1) (q := 2)
      (by norm_num) (measurable_EE f).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_enorm, Measure.restrict_apply_univ] at hcs
    have hs : (∫⁻ w in K, ‖EE f w‖ₑ) ^ 2 ≤ (C * ‖f‖ₑ) ^ 2 := by
      calc (∫⁻ w in K, ‖EE f w‖ₑ) ^ 2
          ≤ (eLpNorm (EE f) 2 (volume.restrict K) * volume K ^ (1 / 2 : ℝ)) ^ 2 := by
            gcongr
            simpa [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using hcs
        _ = (∫⁻ w in K, ‖EE f w‖ₑ ^ 2) * volume K := by
            rw [mul_pow, eLpNorm_sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
            norm_num
        _ ≤ (N * ‖f‖ₑ ^ 2) * volume K := by gcongr
        _ ≤ (C * ‖f‖ₑ) ^ 2 := by
            rw [mul_pow, sq C]
            calc (N * ‖f‖ₑ ^ 2) * volume K = (N * volume K) * ‖f‖ₑ ^ 2 := by ring
              _ ≤ (C * C) * ‖f‖ₑ ^ 2 := by
                gcongr
                · exact le_self_add
                · exact le_add_self
    exact (ENNReal.pow_le_pow_left_iff two_ne_zero).1 hs
  have hfinite : C * ‖f‖ₑ ≠ ⊤ := ENNReal.mul_ne_top hCt enorm_ne_top
  have hi : IntegrableOn (EE f) K volume := ⟨(measurable_EE f).aestronglyMeasurable, h2.trans_lt hfinite.lt_top⟩
  refine ⟨hi, ?_⟩
  rw [integral_norm_eq_lintegral_enorm hi.aestronglyMeasurable]
  refine (ENNReal.toReal_mono hfinite h2).trans ?_
  rw [ENNReal.toReal_mul, toReal_enorm]

theorem locInt_EE (f : H) : LocInt (EE f) := fun _ hK => ((local_L1E hK).choose_spec.2 f).1

/-! ## 3. The smoothed even extension -/

/-- The even extension of `f`, smoothed by the kernel. -/
noncomputable def psiE (f : H) : ℂ → ℂ := op Phi0 (EE f)

theorem psiE_smooth (f : H) (n : ℕ) : ContDiffOn ℝ n (psiE f) upper := op_contDiffOn (locInt_EE f) n good_Phi0

theorem psiE_add (f g : H) (z : ℍ) : psiE (f + g) z = psiE f z + psiE g z := by
  have hz := coe_mem_upper z
  rw [psiE, op_congr (EE_add f g), op, psiE, psiE, op, op,
    ← integral_add (good_Phi0.integrable (locInt_EE f) hz) (good_Phi0.integrable (locInt_EE g) hz)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [add_smul]

theorem psiE_smul (c : ℂ) (f : H) (z : ℂ) : psiE (c • f) z = c * psiE f z := by
  rw [psiE, op_congr (EE_smul c f), op, psiE, op, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [smul_eq_mul]
  ring

/-- **An even function stays even** under the smoothing operator. -/
theorem op_even {F : ℍ → ℂ} (hF : EvenF F) : EvenF fun z : ℍ => op Phi0 F z := by
  intro g z
  simp only [op]
  rw [← integral_smul_eq_self (μ := volume) (fun w : ℍ => F w • Phi0 ((g • z : ℍ), w)) (g := g)]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only [hF g w, Phi0_inv]

theorem psiE_even (f : H) : EvenF fun z : ℍ => psiE f z := op_even (even_EE f)

theorem psiE_continuous (f : H) : Continuous fun z : ℍ => psiE f z := by
  rw [← continuousOn_univ]
  exact (psiE_smooth f 0).continuousOn.comp continuous_coe.continuousOn fun z _ => coe_mem_upper z

/-! ## 4. Bounds on the tile and the operator -/

/-- **An even function pushed through a point-pair kernel is bounded on the tile by its own norm** (`schur`). -/
theorem bound_tileE {b : ℝ → ℝ} (hb : Cut b) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ F : ℍ → ℂ, Measurable F → EvenF F →
    ∫⁻ z in tile, (∫⁻ w : ℍ, ENNReal.ofReal |b (uu z w)| * ‖F w‖ₑ) ^ 2 ≤ C ^ 2 * ∫⁻ z in tile, ‖F z‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := kernel_mass hb
  refine ⟨C, hC, fun F hF hev => ?_⟩
  exact schur (B := fun p => ENNReal.ofReal |b (uu p.1 p.2)|) (measurable_B hb)
    (fun g p => by show ENNReal.ofReal |b (uu (g • p.1 : ℍ) (g • p.2 : ℍ))| = _; rw [uu_smul])
    (fun z w => by simp only [uu_symm (z : ℂ) w]) h hF.enorm fun g z => hev.enorm g z

theorem psiE_sq : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : H, ∫⁻ z in tile, ‖psiE f z‖ₑ ^ 2 ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := bound_tileE hb_cut
  refine ⟨C, hC, fun f => ?_⟩
  rw [← sq_EE f]
  refine le_trans (lintegral_mono fun z => ?_) (h (EE f) (measurable_EE f) (even_EE f))
  gcongr
  exact enorm_op_le _ _

theorem memLp_psiE (f : H) : MemLp (fun z : ℍ => psiE f z) 2 ((volume : Measure ℍ).restrict tile) := by
  obtain ⟨C, hC, h⟩ := psiE_sq
  exact memLp_of_sq (psiE_continuous f) (ne_top_of_le_ne_top (by finiteness) (h f))

/-- The smoothing operator on the even sector of `H`. -/
noncomputable def KopE : H →L[ℂ] H :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun f => (memLp_psiE f).toLp _
      map_add' := fun f g => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => psiE_add f g z)
      map_smul' := fun c f => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (ae_of_all _ fun z => psiE_smul c f z) } (by
    obtain ⟨C, hC, h⟩ := psiE_sq
    refine ⟨C.toReal, fun f => ?_⟩
    show ‖(memLp_psiE f).toLp _‖ ≤ _
    have h1 : ‖(memLp_psiE f).toLp _‖ₑ ≤ C * ‖f‖ₑ := by
      rw [Lp.enorm_toLp]
      refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
      rw [eLpNorm_sq, mul_pow]
      exact h f
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    rwa [toReal_enorm, ENNReal.toReal_mul, toReal_enorm] at h2)

theorem KopE_ae (f : H) : (KopE f : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => psiE f z := (memLp_psiE f).coeFn_toLp

theorem EE_KopE (f : H) : EE (KopE f) =ᵐ[volume] fun z => psiE f z := EE_ae (psiE_even f) (KopE_ae f)

/-- The pairing of `psiE f` with `g` as a double integral, which folding makes symmetric. -/
theorem pair_symmE (f g : H) :
    ∫ z in tile, EE g z * conj (psiE f z) = ∫ z in tile, psiE g z * conj (EE f z) := by
  let Φ : ℍ × ℍ → ℂ := fun p => EE g p.1 * (conj (EE f p.2) * Phi0 (p.1, p.2))
  have hP : Measurable fun p : ℍ × ℍ => Phi0 (p.1, p.2) :=
    (Complex.continuous_ofReal.comp (hb_cut.1.comp continuous_uu)).measurable
  have hm : Measurable Φ := ((measurable_EE g).comp measurable_fst).mul
    ((Complex.continuous_conj.measurable.comp ((measurable_EE f).comp measurable_snd)).mul hP)
  have hconj : ∀ z w : ℂ, conj (Phi0 (z, w)) = Phi0 (z, w) := fun z w => Complex.conj_ofReal _
  have hi : ∀ (a : W) p, Φ (a • p) = Φ p := by
    intro a p
    show EE g (a • p.1) * (conj (EE f (a • p.2)) * Phi0 ((a • p.1 : ℍ), (a • p.2 : ℍ))) = _
    rw [even_EE g, even_EE f, Phi0_inv]
  have hint : IntegrableOn Φ (tile ×ˢ (univ : Set ℍ)) (volume.prod volume) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ hm.enorm.aemeasurable]
    obtain ⟨C, hC, h⟩ := bound_tileE hb_cut
    have h1 := h (EE f) (measurable_EE f) (even_EE f)
    rw [sq_EE] at h1
    calc ∫⁻ z in tile, ∫⁻ w, ‖Φ (z, w)‖ₑ
        = ∫⁻ z in tile, ‖EE g z‖ₑ * ∫⁻ w : ℍ, ENNReal.ofReal |hb (uu z w)| * ‖EE f w‖ₑ := by
          refine lintegral_congr fun z => ?_
          rw [← lintegral_const_mul]
          · refine lintegral_congr fun w => ?_
            simp only [Φ, enorm_mul]
            congr 1
            rw [mul_comm]
            congr 1
            · rw [Phi0, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs]
            · rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
          · exact ((measurable_B hb_cut).comp measurable_prodMk_left).mul (measurable_EE f).enorm
      _ ≤ ∫⁻ z in tile, (‖EE g z‖ₑ ^ 2 + (∫⁻ w : ℍ, ENNReal.ofReal |hb (uu z w)| * ‖EE f w‖ₑ) ^ 2) :=
          lintegral_mono fun z => mul_le_sq_add _ _
      _ = ‖g‖ₑ ^ 2 + ∫⁻ z in tile, (∫⁻ w : ℍ, ENNReal.ofReal |hb (uu z w)| * ‖EE f w‖ₑ) ^ 2 := by
          rw [lintegral_add_left ((measurable_EE g).enorm.pow_const 2), sq_EE]
      _ ≤ ‖g‖ₑ ^ 2 + C ^ 2 * ‖f‖ₑ ^ 2 := by gcongr
      _ < ⊤ := by finiteness
  have h := fold_integral hi hint
  have e1 : ∀ z : ℍ, ∫ w, Φ (z, w) = EE g z * conj (psiE f z) := by
    intro z
    rw [psiE, op, ← integral_conj, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [Φ, smul_eq_mul, map_mul, hconj]
  have e2 : ∀ z : ℍ, ∫ w, Φ (w, z) = psiE g z * conj (EE f z) := by
    intro z
    rw [psiE, op, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [Φ, smul_eq_mul, Phi0_symm (w : ℂ) z]
    ring
  simpa only [e1, e2] using h

theorem coe_ae_EE (f : H) : (f : ℍ → ℂ) =ᵐ[volume.restrict tile] EE f := by
  filter_upwards [ae_restrict_mem measurableSet_tile] with z hz
  rw [EE_tile f hz]

/-- **The even smoothing operator is symmetric.** -/
theorem KopE_symm (f g : H) : inner ℂ (KopE f) g = inner ℂ f (KopE g) := by
  rw [inner_eq _ _ (KopE_ae f) (coe_ae_EE g), inner_eq _ _ (coe_ae_EE f) (KopE_ae g)]
  exact pair_symmE f g

/-! ## 5. The energy of `psiE f` -/

theorem grad_leE {d : (ℂ → ℂ) → ℝ × ℝ → ℂ}
    (hop : ∀ F : ℍ → ℂ, LocInt F → ∀ p : ℝ × ℝ, 0 < p.2 →
      d (op Phi0 F) p = ∫ w : ℍ, F w * d (fun z => Phi0 (z, w)) p)
    (hle : ∀ (w : ℍ) (p : ℝ × ℝ), 0 < p.2 → p.2 * ‖d (fun z => Phi0 (z, w)) p‖ ≤ b1 (uu (p.1 + p.2 * Complex.I) w))
    (f : H) (z : ℍ) : ENNReal.ofReal z.im * ‖d (psiE f) (z.re, z.im)‖ₑ ≤
      ∫⁻ w : ℍ, ENNReal.ofReal |b1 (uu z w)| * ‖EE f w‖ₑ := by
  rw [psiE, hop _ (locInt_EE f) (z.re, z.im) z.im_pos]
  calc ENNReal.ofReal z.im * ‖∫ w : ℍ, EE f w * d (fun z => Phi0 (z, w)) (z.re, z.im)‖ₑ
      ≤ ENNReal.ofReal z.im * ∫⁻ w : ℍ, ‖EE f w * d (fun z => Phi0 (z, w)) (z.re, z.im)‖ₑ := by
        gcongr
        exact enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ w : ℍ, ENNReal.ofReal z.im * ‖EE f w * d (fun z => Phi0 (z, w)) (z.re, z.im)‖ₑ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ w : ℍ, ENNReal.ofReal |b1 (uu z w)| * ‖EE f w‖ₑ := by
        refine lintegral_mono fun w => ?_
        have h := hle w (z.re, z.im) z.im_pos
        rw [coe_eq] at h
        rw [enorm_mul, mul_comm (‖EE f w‖ₑ), ← mul_assoc]
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_mul z.im_pos.le]
        exact ENNReal.ofReal_le_ofReal (h.trans (le_abs_self _))

/-- **The energy of `psiE f` is at most a constant times `‖f‖²`.** -/
theorem gradE_sq : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : H,
    ∫⁻ p in table, ENNReal.ofReal (‖px (psiE f) p‖ ^ 2) ≤ C ^ 2 * ‖f‖ₑ ^ 2 ∧
    ∫⁻ p in table, ENNReal.ofReal (‖py (psiE f) p‖ ^ 2) ≤ C ^ 2 * ‖f‖ₑ ^ 2 := by
  obtain ⟨C, hC, h⟩ := bound_tileE b1_cut
  refine ⟨C, hC, fun f => ?_⟩
  have hs : ContDiffOn ℝ 1 (psiE f) upper := by exact_mod_cast psiE_smooth f 1
  have hf := h (EE f) (measurable_EE f) (even_EE f)
  rw [sq_EE] at hf
  constructor
  · rw [lintegral_tile_grad (continuousOn_px hs)]
    refine le_trans (lintegral_mono fun z => ?_) hf
    gcongr
    exact grad_leE (d := px) (fun F hF p hp => px_op good_Phi0 hF hp) (fun w p hp => px_Phi0_le w hp) f z
  · rw [lintegral_tile_grad (continuousOn_py hs)]
    refine le_trans (lintegral_mono fun z => ?_) hf
    gcongr
    exact grad_leE (d := py) (fun F hF p hp => py_op good_Phi0 hF hp) (fun w p hp => py_Phi0_le w hp) f z

end RH.WaveSystem.TrackC2
