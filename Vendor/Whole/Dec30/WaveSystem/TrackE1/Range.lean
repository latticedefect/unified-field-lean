import Vendor.Whole.Dec30.WaveSystem.TrackE1.LineDense

/-!
# Layer 2c, Track E1, module 6: the range of the Eisenstein transform is the symmetric subspace

**Tree hits used by name.**
* `RH.Paths.Scattering.phi_conj_vendored` (`φ(s̄) = conj φ(s)`, `Vendor/Nov01/Scattering.lean`); module 2's
  `norm_phi_line_neg` (from `norm_phi_of_re_eq_half_vendored`): together `φ(½ − it) φ(½ + it) = 1`, the unitarity of the
  scattering matrix on the line (`φ(s)φ(1 − s) = 1`, the tree's `phi_one_sub_vendored`, read there).
* `TrackD2.phiT_half` (`φ(½) := −1`, `TrackD2/PhiStrip.lean`).
* Module 4: `uL`, `uL_eq`, `norm_uL`, `memLp_refl`, `eisT_ae`, `eisTL2`, `eisTL2_ae`, `QcL`, `denseRange_QcL`,
  `eisTransform`, `eisTransformCLM_QcL`, `kap`. Module 5: `AL`, `AL_ae`, **`denseRange_AL`**.
* `TrackB/HalfLine.lean` (`mem_DmL2_orth_iff`): the pattern of a.e. support arguments in `L²(ℝ)`.
* Mathlib: `MeasurePreserving.quasiMeasurePreserving`, `eLpNorm_comp_measurePreserving`, `eLpNorm_congr_norm_ae`,
  `IsUniformInducing.isComplete_range`, `indicatorConstLp`, `norm_indicatorConstLp`.

**Here.**
* **`phi_mul_line`**: `φ(½ − it) φ(½ + it) = 1`; **`eisT_neg`**, the functional equation on the line:
  `eisT P(−t) = φ(½ + it) eisT P(t)` for every `t`.
* **`Jop : L2 →ₗᵢ[ℂ] L2`**, `(JF)(t) = φ(½ − it) F(−t)`, an isometric involution (**`Jop_Jop`**).
* **`Sym`** `= {F : JF = F}`, closed, with **`mem_Sym`**: `F ∈ Sym ↔ F(−t) = φ(½ + it) F(t)` for a.e. `t`.
* **`eisTL2_eq`**: `eisTL2 P = A P + J(A P)` with `A P = ĥ_P(½ + i·)`; so `eisTL2 P ∈ Sym`.
* **`range_eisTransform`**: `LinearMap.range eisTransform.toLinearMap = Sym`. The Eisenstein transform is an isometry of
  the continuous subspace **onto** the functions on the line obeying the functional equation.
* **`Sym_ne_bot`**, **`exists_eisTransform_ne_zero`**: the symmetric subspace, hence the continuous subspace and the
  transform, are not zero (a bump on `(1, 2)` plus its reflection).

**What it teaches.** The functional equation of the Eisenstein series, `E(·, 1 − s) = φ(1 − s) E(·, s)`, read on the critical
line, is all that constrains the transform: every square-integrable function on the line with `F(−t) = φ(½ + it)F(t)` is the
transform of a unique element of the continuous subspace. Since `|φ| = 1` there, such an `F` is determined by its values for
`t > 0`, freely: the continuous spectrum of the space of lattices is one copy of `L²(ℝ₊)`, each `t > 0` (eigenvalue
`¼ + t²`) carried once. Nothing about the zeros of `ζ` enters; they sit in `φ` only as phases on the line.

**What is not here.** The identification of `Sym` with `L²(ℝ₊)` by restriction (module 7, `HalfLine.lean`), and the
Laplacian as multiplication by `¼ + t²` (Track E2).
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaveSystem.TrackE1

open Complex MeasureTheory Set Filter
open RH.WaveSystem (Profile hhat eisT)
open RH.Paths.Scattering (phi)
open scoped ComplexConjugate Topology Real

/-! ## 1. The scattering function on the line, and the functional equation -/

theorem phi_conj_line (t : ℝ) : conj (phi (1 / 2 - t * I)) = phi (1 / 2 + t * I) := by
  rw [← RH.Paths.Scattering.phi_conj_vendored]
  congr 1
  apply Complex.ext <;> simp

/-- **`φ(½ − it) φ(½ + it) = 1`.** -/
theorem phi_mul_line (t : ℝ) : phi (1 / 2 - t * I) * phi (1 / 2 + t * I) = 1 := by
  rw [← phi_conj_line, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phi_line_neg]
  simp

/-- **The functional equation on the line**: `eisT P(−t) = φ(½ + it) eisT P(t)`. -/
theorem eisT_neg (P : Profile) (t : ℝ) : eisT P (-t) = phi (1 / 2 + t * I) * eisT P t := by
  have hm : (1 / 2 : ℂ) + ((-t : ℝ) : ℂ) * I = 1 / 2 - t * I := by push_cast; ring
  have hp : (1 / 2 : ℂ) - ((-t : ℝ) : ℂ) * I = 1 / 2 + t * I := by push_cast; ring
  unfold eisT
  rw [hm, hp]
  linear_combination (-hhat P (1 / 2 - t * I)) * phi_mul_line t

theorem uL_neg_eq {t : ℝ} (ht : t ≠ 0) : uL (-t) = phi (1 / 2 + t * I) := by
  rw [uL_eq (neg_ne_zero.2 ht)]
  congr 1
  push_cast
  ring

theorem uL_mul_uL_neg (t : ℝ) : uL t * uL (-t) = 1 := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h : uL 0 = -1 := by
      simp only [uL, Complex.ofReal_zero, zero_mul, sub_zero]
      exact TrackD2.phiT_half
    rw [neg_zero, h]
    norm_num
  · rw [uL_eq ht, uL_neg_eq ht, phi_mul_line]

/-! ## 2. The reflection -/

theorem ae_comp_neg {p : ℝ → Prop} (h : ∀ᵐ t ∂(volume : Measure ℝ), p t) : ∀ᵐ t ∂(volume : Measure ℝ), p (-t) :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h

theorem Jop_add_aux (F G : L2) :
    (memLp_refl (Lp.memLp (F + G))).toLp (fun t => uL t * (F + G : L2) (-t)) =
      (memLp_refl (Lp.memLp F)).toLp (fun t => uL t * F (-t)) +
        (memLp_refl (Lp.memLp G)).toLp (fun t => uL t * G (-t)) := by
  refine Lp.ext ?_
  filter_upwards [(memLp_refl (Lp.memLp (F + G))).coeFn_toLp, (memLp_refl (Lp.memLp F)).coeFn_toLp,
    (memLp_refl (Lp.memLp G)).coeFn_toLp,
    Lp.coeFn_add ((memLp_refl (Lp.memLp F)).toLp (fun t => uL t * F (-t)))
      ((memLp_refl (Lp.memLp G)).toLp (fun t => uL t * G (-t))),
    ae_comp_neg (Lp.coeFn_add F G)] with t h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]

theorem Jop_smul_aux (c : ℂ) (F : L2) :
    (memLp_refl (Lp.memLp (c • F))).toLp (fun t => uL t * (c • F : L2) (-t)) =
      c • (memLp_refl (Lp.memLp F)).toLp (fun t => uL t * F (-t)) := by
  refine Lp.ext ?_
  filter_upwards [(memLp_refl (Lp.memLp (c • F))).coeFn_toLp, (memLp_refl (Lp.memLp F)).coeFn_toLp,
    Lp.coeFn_smul c ((memLp_refl (Lp.memLp F)).toLp (fun t => uL t * F (-t))),
    ae_comp_neg (Lp.coeFn_smul c F)] with t h1 h2 h3 h4
  rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem Jop_norm_aux (F : L2) : ‖(memLp_refl (Lp.memLp F)).toLp (fun t => uL t * F (-t))‖ = ‖F‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]
  congr 1
  rw [eLpNorm_congr_norm_ae (g := fun t => F (-t)) (ae_of_all _ fun t => by rw [norm_mul, norm_uL, one_mul])]
  exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable F) (Measure.measurePreserving_neg volume)

/-- **The reflection** `(JF)(t) = φ(½ − it) F(−t)`, an isometry of `L²(ℝ)`. -/
def Jop : L2 →ₗᵢ[ℂ] L2 where
  toFun F := (memLp_refl (Lp.memLp F)).toLp (fun t => uL t * F (-t))
  map_add' := Jop_add_aux
  map_smul' := Jop_smul_aux
  norm_map' := Jop_norm_aux

theorem Jop_ae (F : L2) : (Jop F : ℝ → ℂ) =ᵐ[volume] fun t => uL t * F (-t) :=
  (memLp_refl (Lp.memLp F)).coeFn_toLp

/-- **`J` is an involution**: `J² = 1`, from `φ(½ − it) φ(½ + it) = 1`. -/
theorem Jop_Jop (F : L2) : Jop (Jop F) = F := by
  refine Lp.ext ?_
  filter_upwards [Jop_ae (Jop F), ae_comp_neg (Jop_ae F)] with t h1 h2
  rw [h1, h2]
  simp only [neg_neg]
  rw [← mul_assoc, uL_mul_uL_neg, one_mul]

/-! ## 3. The symmetric subspace -/

/-- **The symmetric subspace**: the functions on the line fixed by `J`. -/
def Sym : Submodule ℂ L2 := LinearMap.ker (Jop.toLinearMap - LinearMap.id)

theorem mem_Sym_iff_J {F : L2} : F ∈ Sym ↔ Jop F = F := by
  simp [Sym, sub_eq_zero]

theorem isClosed_Sym : IsClosed (Sym : Set L2) := by
  have e : (Sym : Set L2) = {F | Jop F = F} := by
    ext F
    exact mem_Sym_iff_J
  rw [e]
  exact isClosed_eq Jop.continuous continuous_id

/-- **`F ∈ Sym` iff `F(−t) = φ(½ + it) F(t)` for almost every `t`.** -/
theorem mem_Sym {F : L2} : F ∈ Sym ↔ ∀ᵐ t ∂(volume : Measure ℝ), F (-t) = phi (1 / 2 + t * I) * F t := by
  rw [mem_Sym_iff_J]
  constructor
  · intro hJ
    have h1 : ∀ᵐ t ∂(volume : Measure ℝ), uL t * F (-t) = F t := by
      filter_upwards [Jop_ae F] with t ht
      rw [← ht, hJ]
    filter_upwards [ae_comp_neg h1, ae_ne_zero] with t h2 h3
    rw [neg_neg, uL_neg_eq h3] at h2
    exact h2.symm
  · intro h
    refine Lp.ext ?_
    filter_upwards [Jop_ae F, h, ae_ne_zero] with t h1 h2 h3
    rw [h1, h2, ← uL_neg_eq h3, ← mul_assoc, uL_mul_uL_neg, one_mul]

/-- **`eisTL2 P = A P + J(A P)`**, `A P` the class of `t ↦ ĥ_P(½ + it)`. -/
theorem eisTL2_eq (P : Profile) : eisTL2 P = AL P + Jop (AL P) := by
  refine Lp.ext ?_
  filter_upwards [eisTL2_ae P, eisT_ae P, Lp.coeFn_add (AL P) (Jop (AL P)), AL_ae P, Jop_ae (AL P),
    ae_comp_neg (AL_ae P)] with t h1 h2 h3 h4 h5 h6
  rw [h1, h2, h3, Pi.add_apply, h4, h5, h6]

/-- **The Eisenstein transform of a profile obeys the functional equation.** -/
theorem eisTL2_mem_Sym (P : Profile) : eisTL2 P ∈ Sym := by
  rw [mem_Sym_iff_J, eisTL2_eq, map_add, Jop_Jop, add_comm]

/-! ## 4. The range -/

theorem range_le_Sym : LinearMap.range eisTransform.toLinearMap ≤ Sym := by
  rintro _ ⟨x, rfl⟩
  refine denseRange_QcL.induction_on x (isClosed_Sym.preimage eisTransform.continuous) fun P => ?_
  change eisTransformCLM (QcL P) ∈ Sym
  rw [eisTransformCLM_QcL]
  exact Sym.smul_mem kap (eisTL2_mem_Sym P)

theorem isClosed_range_eisTransform : IsClosed (LinearMap.range eisTransform.toLinearMap : Set L2) := by
  rw [LinearMap.coe_range]
  exact eisTransform.isometry.isUniformInducing.isComplete_range.isClosed

theorem kap_ne_zero : kap ≠ 0 := by
  rw [kap, Complex.ofReal_ne_zero]
  have : 0 < Real.sqrt (8 * π) := Real.sqrt_pos.2 (by positivity)
  exact inv_ne_zero this.ne'

theorem eisTL2_mem_range (P : Profile) : eisTL2 P ∈ LinearMap.range eisTransform.toLinearMap := by
  have h : eisTransform (QcL P) = kap • eisTL2 P := eisTransformCLM_QcL P
  have h2 : eisTL2 P = kap⁻¹ • eisTransform (QcL P) := by
    rw [h, smul_smul, inv_mul_cancel₀ kap_ne_zero, one_smul]
  rw [h2]
  exact (LinearMap.range eisTransform.toLinearMap).smul_mem _ (LinearMap.mem_range_self _ _)

theorem Sym_le_range : Sym ≤ LinearMap.range eisTransform.toLinearMap := by
  intro F hF
  have hJ : Jop F = F := mem_Sym_iff_J.1 hF
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (denseRange_AL F)
  choose P hP using hu
  have h1 : Tendsto (fun n => eisTL2 (P n)) atTop (𝓝 (F + Jop F)) := by
    refine (hlim.add ((Jop.continuous.tendsto F).comp hlim)).congr fun n => ?_
    simp only [Function.comp_apply]
    rw [eisTL2_eq, hP n]
  rw [hJ] at h1
  have h2F : F + F ∈ LinearMap.range eisTransform.toLinearMap :=
    isClosed_range_eisTransform.mem_of_tendsto h1 (Eventually.of_forall fun n => eisTL2_mem_range (P n))
  have e : F = (2 : ℂ)⁻¹ • (F + F) := by
    rw [← two_smul ℂ F, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [e]
  exact (LinearMap.range eisTransform.toLinearMap).smul_mem _ h2F

/-- **The range of the Eisenstein transform is the symmetric subspace**: `eisTransform` is a linear isometry of the
continuous subspace onto `{F ∈ L²(ℝ) : F(−t) = φ(½ + it) F(t) a.e.}`. -/
theorem range_eisTransform : LinearMap.range eisTransform.toLinearMap = Sym :=
  le_antisymm range_le_Sym Sym_le_range

/-! ## 5. Not trivial -/

/-- **The symmetric subspace is not zero**: for `F = 1_{(1, 2)}`, `F + JF ∈ Sym` and `⟪F, F + JF⟫ = ‖F‖² = 1`. -/
theorem Sym_ne_bot : Sym ≠ ⊥ := by
  have hμ : (volume : Measure ℝ) (Ioo 1 2) ≠ ⊤ := by simp [Real.volume_Ioo]
  set F : L2 := indicatorConstLp 2 measurableSet_Ioo hμ (1 : ℂ) with hFdef
  have hF : (F : ℝ → ℂ) =ᵐ[volume] (Ioo (1 : ℝ) 2).indicator fun _ => (1 : ℂ) := indicatorConstLp_coeFn
  have hG : F + Jop F ∈ Sym := mem_Sym_iff_J.2 (by rw [map_add, Jop_Jop, add_comm])
  have hinner : inner ℂ F (Jop F) = 0 := by
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hF, Jop_ae F, ae_comp_neg hF] with t h1 h2 h3
    rw [Pi.zero_apply, h1, h2, h3]
    by_cases ht : t ∈ Ioo (1 : ℝ) 2
    · have hn : -t ∉ Ioo (1 : ℝ) 2 := fun h => by linarith [h.1, ht.1]
      rw [indicator_of_notMem hn, mul_zero, inner_zero_right]
    · rw [indicator_of_notMem ht, inner_zero_left]
  have hnorm : ‖F‖ = 1 := by
    rw [hFdef, norm_indicatorConstLp (by norm_num) (by norm_num), Real.volume_real_Ioo]
    norm_num
  intro hbot
  have h0 : F + Jop F = 0 := by
    rw [hbot] at hG
    exact (Submodule.mem_bot ℂ).1 hG
  have h1 : inner ℂ F (F + Jop F) = 0 := by rw [h0, inner_zero_right]
  rw [inner_add_right, hinner, add_zero, inner_self_eq_norm_sq_to_K, hnorm] at h1
  norm_num at h1

/-- **The Eisenstein transform is not the zero map.** -/
theorem exists_eisTransform_ne_zero : ∃ x : Hc, eisTransform x ≠ 0 := by
  obtain ⟨G, hG, hG0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot Sym_ne_bot
  rw [← range_eisTransform] at hG
  obtain ⟨x, rfl⟩ := hG
  exact ⟨x, hG0⟩

end RH.WaveSystem.TrackE1
