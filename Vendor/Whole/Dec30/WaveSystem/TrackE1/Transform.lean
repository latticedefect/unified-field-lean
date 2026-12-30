import Vendor.Whole.Dec30.WaveSystem.TrackE1.Decomp

/-!
# Layer 2c, Track E1, module 4: the Eisenstein transform as an isometry of the continuous subspace

**Tree hits used by name.**
* `RH.WaveSystem.eisT` (`WaveSystem/Profile.lean`); `TrackD2.differentiable_hhat` (`TrackD2/Transform.lean`);
  `TrackD2.phiT`, `phiT_of_ne`, `phiT_differentiableAt`, `norm_phiT_line` (`TrackD2/PhiStrip.lean`): `φ` with the removable
  value `φ(½) = −1`, continuous and of modulus one on the whole critical line.
* `RH.WaveSystem.TrackD1.inner_one_pseis` (`⟪1, Ψ_P⟫ = ½ ĥ(1)`).
* Module 1: `pseisH_add`, `pseisH_smul`, `hhat_add`, `hhat_smul`, `eisT_add`, `eisT_smul`, `span_range_pseisH`.
* Module 2: `Qv`, `cconst`, `inner_oneH_Qv`, **`norm_sq_Qv`** (`‖Ψ_P − cconst P · 1‖² = (1/8π) ∫ ‖eisT P‖²`, from
  `plancherel_pseis` through `norm_sq_pseis`), `integrable_norm_hhat_sq`.
* Module 3: `Kc`, `Hc`, `mem_Hc`, `oneH_mem_Kc`, `pseisH_mem_Kc`.
* Mathlib: **`LinearMap.extendOfNorm`**, `LinearMap.extendOfNorm_eq` (as in the tree's `TraceClass.lean` and
  `YM/Heat/Imaginary.lean`), `DenseRange.induction_on`, `MemLp.comp_measurePreserving`, `MemLp.of_le`, `L2.inner_def`.

**Here.**
* `L2 = L²(ℝ, dt)`; `hL P t = ĥ(½ + it)`, `uL t = φ(½ − it)` (continuous, `‖uL t‖ = 1`), **`eisT_ae`**:
  `eisT P = hL P + uL · hL P(−·)` a.e.; `memLp_refl`; **`memLp_eisT`**.
* **`eisTL2 P : L2`**, the class of `t ↦ eisT P t`, linear in `P`, with **`norm_sq_eisTL2`**: `‖eisTL2 P‖² = ∫ ‖eisT P‖²`.
* `QL P = Qv P = Ψ_P − (3ĥ(1)/π)·1` as a linear map into `Hc` (`QcL`), and **`denseRange_QcL`**: these vectors are dense in
  `Hc` (through the continuous projection `projOff` off the constants, which fixes `Hc` and sends `Ψ_P` to `Qv P`).
* `EL P = (8π)^{−½} eisTL2 P`, with **`norm_EL`**: `‖EL P‖ = ‖Qv P‖` (module 2).
* **`eisTransform : Hc →ₗᵢ[ℂ] L2`**, the extension of `Qv P ↦ (8π)^{−½} eisTL2 P` by continuity, with
  **`eisTransform_pseis`**: `eisTransform (Ψ_P − (3ĥ_P(1)/π)·1) = (8π)^{−½} eisTL2 P`, `eisTransform_pseis_ae` (the same as
  functions of `t`), and **`inner_eisTransform`**: `⟪Tf, Tg⟫ = ⟪f, g⟫`.

Normalisation, checked against `plancherel_pseis`: `‖Ψ_P − c_P·1‖² = (1/8π) ∫ ‖eisT P(t)‖² dt` and
`eisT P = 2⟪E(·, ½ + it), Ψ_P⟫_{tile}` (`eisCoeff_eq`), so `(8π)^{−½} eisT P(t) = (2π)^{−½} ⟪E_t, Ψ_P⟫`: the isometry onto
`L²(ℝ, dt)` is `f ↦ (2π)^{−½} ⟪E(·, ½ + it), f⟫`, i.e. `f ↦ ⟪E_t, f⟫` into `L²(ℝ, dt/2π)`, as in step 5 of the plan.

**What is not here.** The range (module 6) and the density on the line (module 5).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackE1

open Complex MeasureTheory Set Filter
open RH.BilliardBound (H)
open RH.WaveSystem (Profile hhat eisT)
open RH.WaveSystem.TrackD1 (pseisH oneH)
open scoped ComplexConjugate Topology Real

/-- `L²(ℝ, dt)`. -/
abbrev L2 : Type := Lp ℂ 2 (volume : Measure ℝ)

/-! ## 1. The pieces of the Eisenstein transform on the line -/

/-- `ĥ` on the critical line: `hL P t = ĥ(½ + it)`. -/
def hL (P : Profile) (t : ℝ) : ℂ := hhat P (1 / 2 + t * I)

theorem continuous_hL (P : Profile) : Continuous (hL P) :=
  (TrackD2.differentiable_hhat P).continuous.comp (by fun_prop)

theorem memLp_hL (P : Profile) : MemLp (hL P) 2 volume :=
  (memLp_two_iff_integrable_sq_norm (continuous_hL P).aestronglyMeasurable).2 (integrable_norm_hhat_sq P)

theorem hL_add (P Q : Profile) (t : ℝ) : hL (P + Q) t = hL P t + hL Q t := hhat_add P Q _

theorem hL_smul (c : ℂ) (P : Profile) (t : ℝ) : hL (c • P) t = c * hL P t := hhat_smul c P _

theorem hL_neg (P : Profile) (t : ℝ) : hL P (-t) = hhat P (1 / 2 - t * I) := by
  unfold hL
  congr 1
  push_cast
  ring

/-- The scattering coefficient on the line, `uL t = φ(½ − it)` (with `φ(½) = −1`). -/
def uL (t : ℝ) : ℂ := TrackD2.phiT (1 / 2 - t * I)

theorem continuous_uL : Continuous uL := by
  rw [continuous_iff_continuousAt]
  intro t
  have hre : (1 / 2 - (t : ℂ) * I).re = 1 / 2 := by simp
  have h1 : (1 / 2 - (t : ℂ) * I) ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [hre, Complex.one_re] at this
    norm_num at this
  have hd := TrackD2.phiT_differentiableAt (s := 1 / 2 - t * I) hre.ge h1
  show ContinuousAt (TrackD2.phiT ∘ fun t : ℝ => (1 / 2 : ℂ) - t * I) t
  exact ContinuousAt.comp (g := TrackD2.phiT) hd.continuousAt (Continuous.continuousAt (by fun_prop))

theorem norm_uL (t : ℝ) : ‖uL t‖ = 1 := by
  have h := TrackD2.norm_phiT_line (-t)
  unfold uL
  rw [← h]
  congr 2
  push_cast
  ring

theorem ae_ne_zero : ∀ᵐ t : ℝ ∂volume, t ≠ 0 := by
  rw [ae_iff]
  simp

theorem uL_eq {t : ℝ} (ht : t ≠ 0) : uL t = RH.Paths.Scattering.phi (1 / 2 - t * I) := by
  refine TrackD2.phiT_of_ne fun h => ht ?_
  have := congrArg Complex.im h
  simpa using this

/-- **The Eisenstein transform on the line, a.e.**: `eisT P(t) = ĥ(½ + it) + φ(½ − it) ĥ(½ − it)`. -/
theorem eisT_ae (P : Profile) : eisT P =ᵐ[volume] fun t => hL P t + uL t * hL P (-t) := by
  filter_upwards [ae_ne_zero] with t ht
  rw [uL_eq ht, hL_neg]
  rfl

theorem memLp_refl {F : ℝ → ℂ} (hF : MemLp F 2 volume) : MemLp (fun t => uL t * F (-t)) 2 volume := by
  have hneg := Measure.measurePreserving_neg (volume : Measure ℝ)
  refine (hF.comp_measurePreserving hneg).of_le
    (continuous_uL.aestronglyMeasurable.mul (hF.aestronglyMeasurable.comp_measurePreserving hneg))
    (ae_of_all _ fun t => ?_)
  rw [norm_mul, norm_uL, one_mul]
  rfl

theorem memLp_eisT (P : Profile) : MemLp (eisT P) 2 volume :=
  ((memLp_hL P).add (memLp_refl (memLp_hL P))).ae_eq (eisT_ae P).symm

/-! ## 2. The Eisenstein transform of a profile in `L²(ℝ)` -/

/-- **The Eisenstein transform of a profile as an element of `L²(ℝ, dt)`**: the class of `t ↦ eisT P t`. -/
def eisTL2 (P : Profile) : L2 := (memLp_eisT P).toLp (eisT P)

theorem eisTL2_ae (P : Profile) : (eisTL2 P : ℝ → ℂ) =ᵐ[volume] eisT P := (memLp_eisT P).coeFn_toLp

theorem eisTL2_add (P Q : Profile) : eisTL2 (P + Q) = eisTL2 P + eisTL2 Q := by
  refine Lp.ext ?_
  filter_upwards [eisTL2_ae (P + Q), eisTL2_ae P, eisTL2_ae Q, Lp.coeFn_add (eisTL2 P) (eisTL2 Q)] with t h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3, eisT_add]

theorem eisTL2_smul (c : ℂ) (P : Profile) : eisTL2 (c • P) = c • eisTL2 P := by
  refine Lp.ext ?_
  filter_upwards [eisTL2_ae (c • P), eisTL2_ae P, Lp.coeFn_smul c (eisTL2 P)] with t h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, eisT_smul, smul_eq_mul]

/-- `‖F‖² = ∫ ‖F‖²` for the class of a square-integrable function. -/
theorem norm_sq_toLp {F : ℝ → ℂ} (hF : MemLp F 2 volume) : ‖hF.toLp F‖ ^ 2 = ∫ t : ℝ, ‖F t‖ ^ 2 := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def]
  have h : ∫ t : ℝ, inner ℂ ((hF.toLp F : ℝ → ℂ) t) ((hF.toLp F : ℝ → ℂ) t) = ((∫ t : ℝ, ‖F t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hF.coeFn_toLp] with t ht
    rw [ht, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  rw [h]
  exact Complex.ofReal_re _

theorem norm_sq_eisTL2 (P : Profile) : ‖eisTL2 P‖ ^ 2 = ∫ t : ℝ, ‖eisT P t‖ ^ 2 := norm_sq_toLp (memLp_eisT P)

/-! ## 3. The dense subspace of `Hc` -/

theorem Qv_add (P Q : Profile) : Qv (P + Q) = Qv P + Qv Q := by
  unfold Qv cconst
  rw [pseisH_add, hhat_add, mul_add, add_smul]
  abel

theorem Qv_smul (c : ℂ) (P : Profile) : Qv (c • P) = c • Qv P := by
  unfold Qv cconst
  rw [pseisH_smul, hhat_smul, show (3 / π : ℂ) * (c * hhat P 1) = c * ((3 / π : ℂ) * hhat P 1) by ring,
    ← smul_smul, ← smul_sub]

/-- `P ↦ Ψ_P − (3ĥ(1)/π)·1` as a linear map into `L²(tile)`. -/
def QL : Profile →ₗ[ℂ] H where
  toFun := Qv
  map_add' := Qv_add
  map_smul' := Qv_smul

theorem Qv_mem_Hc (P : Profile) : Qv P ∈ Hc :=
  mem_Hc.2 ⟨Kc.sub_mem (pseisH_mem_Kc P) (Kc.smul_mem _ oneH_mem_Kc), inner_oneH_Qv P⟩

/-- `P ↦ Ψ_P − (3ĥ(1)/π)·1` as a linear map into the continuous subspace. -/
def QcL : Profile →ₗ[ℂ] Hc := QL.codRestrict Hc Qv_mem_Hc

@[simp] theorem coe_QcL (P : Profile) : (QcL P : H) = Qv P := rfl

/-- The projection off the constants, `y ↦ y − (⟪1, y⟫/‖1‖²)·1`. -/
def projOff (y : H) : H := y - ((6 / π : ℂ) * inner ℂ oneH y) • oneH

theorem continuous_projOff : Continuous projOff := by
  unfold projOff
  fun_prop

theorem projOff_of_inner {y : H} (hy : inner ℂ oneH y = 0) : projOff y = y := by
  simp [projOff, hy]

theorem projOff_pseisH (P : Profile) : projOff (pseisH P) = Qv P := by
  rw [projOff, TrackD1.inner_one_pseis, Qv, cconst]
  congr 2
  ring

/-- **The vectors `Ψ_P − (3ĥ(1)/π)·1` are dense in the continuous subspace.** -/
theorem denseRange_QcL : DenseRange QcL := by
  intro x
  have hx : (x : H) ∈ closure (Set.range pseisL) := by
    have h := (mem_Hc.1 x.2).1
    rw [Kc, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, span_range_pseisH, LinearMap.coe_range] at h
    exact h
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hx
  choose P hP using hu
  have h1 : Tendsto (fun n => projOff (u n)) atTop (𝓝 (projOff x)) := (continuous_projOff.tendsto _).comp hlim
  rw [projOff_of_inner (mem_Hc.1 x.2).2] at h1
  have h2 : Tendsto (fun n => QcL (P n)) atTop (𝓝 x) := by
    rw [tendsto_subtype_rng]
    refine h1.congr fun n => ?_
    rw [coe_QcL, ← hP n, pseisL_apply, projOff_pseisH]
  exact mem_closure_of_tendsto h2 (Eventually.of_forall fun n => ⟨P n, rfl⟩)

/-! ## 4. The isometry -/

/-- The normalising constant `(8π)^{−½}`. -/
def kap : ℂ := ((Real.sqrt (8 * π))⁻¹ : ℝ)

theorem norm_kap_sq : ‖kap‖ ^ 2 = 1 / (8 * π) := by
  rw [kap, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (by positivity), one_div]

/-- `P ↦ (8π)^{−½} eisTL2 P` as a linear map. -/
def EL : Profile →ₗ[ℂ] L2 where
  toFun P := kap • eisTL2 P
  map_add' P Q := by rw [eisTL2_add, smul_add]
  map_smul' c P := by rw [eisTL2_smul, RingHom.id_apply, smul_comm]

/-- **On the dense subspace the transform preserves norms**: `‖(8π)^{−½} eisTL2 P‖ = ‖Ψ_P − (3ĥ(1)/π)·1‖`. -/
theorem norm_EL (P : Profile) : ‖EL P‖ = ‖QcL P‖ := by
  have h : ‖EL P‖ ^ 2 = ‖QcL P‖ ^ 2 := by
    change ‖kap • eisTL2 P‖ ^ 2 = ‖Qv P‖ ^ 2
    rw [norm_smul, mul_pow, norm_kap_sq, norm_sq_eisTL2, norm_sq_Qv]
  rw [← Real.sqrt_sq (norm_nonneg (EL P)), h, Real.sqrt_sq (norm_nonneg _)]

/-- The extension by continuity, a continuous linear map on `Hc`. -/
def eisTransformCLM : Hc →L[ℂ] L2 := EL.extendOfNorm QcL

theorem eisTransformCLM_QcL (P : Profile) : eisTransformCLM (QcL P) = EL P :=
  LinearMap.extendOfNorm_eq denseRange_QcL ⟨1, fun P => by rw [one_mul, norm_EL]⟩ P

theorem norm_eisTransformCLM (x : Hc) : ‖eisTransformCLM x‖ = ‖x‖ := by
  refine denseRange_QcL.induction_on x (isClosed_eq eisTransformCLM.continuous.norm continuous_norm) fun P => ?_
  rw [eisTransformCLM_QcL, norm_EL]

/-- **The Eisenstein transform**: the linear isometry of the continuous subspace into `L²(ℝ, dt)` extending
`Ψ_P − (3ĥ(1)/π)·1 ↦ (8π)^{−½} eisT P`. -/
def eisTransform : Hc →ₗᵢ[ℂ] L2 :=
  { eisTransformCLM.toLinearMap with norm_map' := norm_eisTransformCLM }

theorem eisTransform_apply (x : Hc) : eisTransform x = eisTransformCLM x := rfl

/-- **The Eisenstein transform on the pseudo-Eisenstein series**:
`eisTransform (Ψ_P − (3ĥ_P(1)/π)·1) = (8π)^{−½} eisTL2 P`. -/
theorem eisTransform_pseis (P : Profile) :
    eisTransform ⟨pseisH P - cconst P • oneH, Qv_mem_Hc P⟩ = kap • eisTL2 P :=
  eisTransformCLM_QcL P

/-- The same, as functions of `t`: `(eisTransform (Ψ_P − c_P·1))(t) = (8π)^{−½} (ĥ(½+it) + φ(½−it) ĥ(½−it))` a.e. -/
theorem eisTransform_pseis_ae (P : Profile) :
    (eisTransform ⟨pseisH P - cconst P • oneH, Qv_mem_Hc P⟩ : ℝ → ℂ) =ᵐ[volume]
      fun t => ((Real.sqrt (8 * π))⁻¹ : ℂ) * eisT P t := by
  rw [eisTransform_pseis]
  filter_upwards [Lp.coeFn_smul kap (eisTL2 P), eisTL2_ae P] with t h1 h2
  rw [h1, Pi.smul_apply, h2, smul_eq_mul, kap]
  push_cast
  rfl

/-- **The Eisenstein transform preserves inner products.** -/
theorem inner_eisTransform (x y : Hc) : inner ℂ (eisTransform x) (eisTransform y) = inner ℂ x y :=
  eisTransform.inner_map_map x y

/-- **The transform is not trivial**: on `Ψ_P − c_P·1` its norm is `(8π)^{−½} ‖eisT P‖_{L²}`. -/
theorem norm_eisTransform_pseis (P : Profile) :
    ‖eisTransform ⟨pseisH P - cconst P • oneH, Qv_mem_Hc P⟩‖ ^ 2 = 1 / (8 * π) * ∫ t : ℝ, ‖eisT P t‖ ^ 2 := by
  rw [eisTransform_pseis, norm_smul, mul_pow, norm_kap_sq, norm_sq_eisTL2]

end RH.WaveSystem.TrackE1
