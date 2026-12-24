import Vendor.Whole.Dec22.HartnollAdelic.WaveCount

/-!
# The waves of the table as an orthogonal family with positive frequencies

* `WaveFamily`: a sequence of odd Hecke waves `ψ j` on Hartnoll–Yang's table with exponents `s_j = ½ + i γ_j`, `γ_j > 0`,
  pairwise orthogonal on the tile; `WaveFamily.ofSeq` turns the sequence of `RH.BilliardBound.exists_heckeWave_seq` into
  one, with the same waves and `γ_j = |Im s_j|`; `nonempty_waveFamily`.
* `gap_le`: `√(4π² − ¼) ≤ γ_j`, from `RH.BilliardBound.wave_on_half_line`.
* `vec`: the class of `ψ j` in `L²` of the tile; `space`: the closed span `K` of these classes; `basis`: the normalised
  waves as a Hilbert basis of `K`.

On the proof path: the Hilbert space on which the Wheeler–DeWitt solutions evolve.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.Evolution

open Complex Set MeasureTheory RH.BilliardBound

open UpperHalfPlane hiding I

open scoped InnerProductSpace ComplexConjugate ENNReal

/-- `s(1 − s)` is the same at `s` and `1 − s`. -/
theorem lap_one_sub (s : ℂ) : RH.SelbergHalf.lap 2 (1 - s) = RH.SelbergHalf.lap 2 s := by
  simp only [RH.SelbergHalf.lap]
  push_cast
  ring

/-- A wave with exponent `s` is a wave with exponent `1 − s`. -/
theorem heckeWave_one_sub {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) : HeckeWave ψ (1 - s) lam :=
  { h with lap := fun z => by rw [lap_one_sub]; exact h.lap z }

/-- The exponent of a wave has nonzero imaginary part, with `4π² − ¼ ≤ (Im s)²`. -/
theorem heckeWave_im {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    s.im ≠ 0 ∧ 4 * Real.pi ^ 2 - 1 / 4 ≤ s.im ^ 2 :=
  (wave_on_half_line (by exact_mod_cast h.smooth 2) h.walls h.finite_energy h.ne
    (fun q hq => h.lap ⟨q.1 + q.2 * I, mem_upper hq.2.2.1⟩)).2

/-- A wave with exponent `s` is a wave with exponent `½ + i |Im s|`. -/
theorem heckeWave_abs {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) :
    HeckeWave ψ (1 / 2 + (|s.im| : ℝ) * I) lam := by
  have hre := h.half
  rcases abs_choice s.im with e | e
  · have : (1 / 2 + (|s.im| : ℝ) * I : ℂ) = s := by
      rw [e]
      apply Complex.ext <;> simp [hre]
    rwa [this]
  · have : (1 / 2 + (|s.im| : ℝ) * I : ℂ) = 1 - s := by
      rw [e]
      apply Complex.ext
      · simp [hre]; norm_num
      · simp
    rw [this]
    exact heckeWave_one_sub h

/-- **A family of waves**: odd Hecke waves `ψ j` with exponents `½ + i γ_j`, `γ_j > 0`, pairwise orthogonal on the tile. -/
structure WaveFamily where
  /-- The waves. -/
  ψ : ℕ → ℂ → ℂ
  /-- The frequencies: the positive roots of `γ_j² = μ_j − ¼`. -/
  γ : ℕ → ℝ
  /-- The Hecke eigenvalues. -/
  lam : ℕ → ℕ → ℂ
  wave : ∀ j, HeckeWave (ψ j) (1 / 2 + (γ j : ℂ) * I) (lam j)
  γ_pos : ∀ j, 0 < γ j
  orth : ∀ i j, i ≠ j → ∫ z in tile, conj (ψ i z) * ψ j z = 0

/-- The family of a sequence of pairwise orthogonal waves, with `γ_j = |Im s_j|`. -/
def WaveFamily.ofSeq {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ} (h : ∀ j, HeckeWave (ψ j) (s j) (lam j))
    (ho : ∀ i j, i ≠ j → ∫ z in tile, conj (ψ i z) * ψ j z = 0) : WaveFamily where
  ψ := ψ
  γ := fun j => |(s j).im|
  lam := lam
  wave := fun j => heckeWave_abs (h j)
  γ_pos := fun j => abs_pos.2 (heckeWave_im (h j)).1
  orth := ho

/-- **Such a family exists** (`RH.BilliardBound.exists_heckeWave_seq`). -/
theorem nonempty_waveFamily : Nonempty WaveFamily := by
  obtain ⟨ψ, s, lam, h, ho⟩ := exists_heckeWave_seq
  exact ⟨WaveFamily.ofSeq h ho⟩

namespace WaveFamily

variable (F : WaveFamily)

/-- The exponent `s_j = ½ + i γ_j`. -/
def expo (j : ℕ) : ℂ := 1 / 2 + (F.γ j : ℂ) * I

/-- **Every frequency is at least `√(4π² − ¼)`.** -/
theorem gap_le (j : ℕ) : √(4 * Real.pi ^ 2 - 1 / 4) ≤ F.γ j := by
  have h := (heckeWave_im (F.wave j)).2
  have e : (1 / 2 + (F.γ j : ℂ) * I).im = F.γ j := by simp
  rw [e] at h
  exact Real.sqrt_le_iff.2 ⟨(F.γ_pos j).le, h⟩

theorem gap_pos : 0 < √(4 * Real.pi ^ 2 - 1 / 4) := by
  apply Real.sqrt_pos.2
  nlinarith [Real.pi_gt_three]

/-- The Laplace eigenvalue is `γ_j² + ¼`. -/
theorem hypLap_wave (j : ℕ) (z : ℍ) :
    RH.Paths.Scattering.hypLap (F.ψ j) z = ((F.γ j : ℂ) ^ 2 + 1 / 4) * F.ψ j z := by
  rw [(F.wave j).lap z]
  congr 1
  simp only [RH.SelbergHalf.lap]
  push_cast
  linear_combination (-(F.γ j : ℂ) ^ 2) * I_sq

/-! ## The classes in `L²` -/

theorem memLp (j : ℕ) : MemLp (fun z : ℍ => F.ψ j z) 2 (volume.restrict tile) := by
  refine ⟨(F.wave j).continuous_upper.aestronglyMeasurable, ?_⟩
  have h := (F.wave j).lintegral_tile_ne_top
  rw [← eLpNorm_sq] at h
  exact lt_top_iff_ne_top.2 fun e => h (by rw [e]; simp)

/-- The class of the wave `ψ j` in `L²` of the tile. -/
def vec (j : ℕ) : H := (F.memLp j).toLp _

theorem vec_ae (j : ℕ) : (F.vec j : ℍ → ℂ) =ᵐ[volume.restrict tile] fun z => F.ψ j z := (F.memLp j).coeFn_toLp

/-- `∫ ψ̄_i ψ_j` over the tile. -/
theorem inner_vec (i j : ℕ) : ⟪F.vec i, F.vec j⟫_ℂ = ∫ z in tile, conj (F.ψ i z) * F.ψ j z := by
  rw [inner_eq _ _ (F.vec_ae i) (F.vec_ae j)]
  simp only [mul_comm]

theorem inner_vec_ne {i j : ℕ} (h : i ≠ j) : ⟪F.vec i, F.vec j⟫_ℂ = 0 := by rw [inner_vec, F.orth i j h]

theorem vec_ne_zero (j : ℕ) : F.vec j ≠ 0 := by
  intro h
  refine (F.wave j).lintegral_tile_ne_zero ?_
  have h1 := F.vec_ae j
  rw [h] at h1
  have h2 : ∀ᵐ z : ℍ ∂(volume : Measure ℍ).restrict tile, ‖F.ψ j z‖ₑ ^ 2 = 0 := by
    filter_upwards [h1, Lp.coeFn_zero ℂ 2 ((volume : Measure ℍ).restrict tile)] with z a b
    rw [← a, b]
    simp
  rw [lintegral_congr_ae h2]
  simp

/-- The mass `∫ |ψ_j|²` of the wave on the tile, `‖vec j‖²`. -/
theorem mass_eq (j : ℕ) : ∫ z in tile, conj (F.ψ j z) * F.ψ j z = ((‖F.vec j‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_vec, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Products of two waves are integrable on the tile. -/
theorem integrable_mul (i j : ℕ) :
    Integrable (fun z : ℍ => conj (F.ψ i z) * F.ψ j z) (volume.restrict tile) :=
  (F.memLp i).star.integrable_mul (F.memLp j)

/-! ## The space spanned by the waves -/

/-- **The space `K`**: the closure in `L²` of the tile of the span of the waves. -/
def space : Submodule ℂ H := (Submodule.span ℂ (range F.vec)).topologicalClosure

instance : CompleteSpace F.space := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The wave as an element of `K`. -/
def vecK (j : ℕ) : F.space := ⟨F.vec j, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨j, rfl⟩)⟩

theorem vecK_ne_zero (j : ℕ) : F.vecK j ≠ 0 := fun h => F.vec_ne_zero j (congrArg Subtype.val h)

/-- The normalised wave. -/
def unitVec (j : ℕ) : F.space := (‖F.vec j‖ : ℂ)⁻¹ • F.vecK j

theorem norm_ne (j : ℕ) : (‖F.vec j‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (F.vec_ne_zero j)

theorem vecK_eq (j : ℕ) : F.vecK j = (‖F.vec j‖ : ℂ) • F.unitVec j := by
  rw [unitVec, smul_smul, mul_inv_cancel₀ (F.norm_ne j), one_smul]

theorem unitVec_orthonormal : Orthonormal ℂ F.unitVec := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · have e : ‖F.vecK j‖ = ‖F.vec j‖ := rfl
    rw [unitVec, norm_smul, norm_inv, norm_real, norm_norm, e, inv_mul_cancel₀ (norm_ne_zero_iff.2 (F.vec_ne_zero j))]
  · have e : ⟪F.vec i, F.vec j⟫_ℂ = 0 := F.inner_vec_ne h
    show ⟪(‖F.vec i‖ : ℂ)⁻¹ • F.vec i, (‖F.vec j‖ : ℂ)⁻¹ • F.vec j⟫_ℂ = 0
    rw [inner_smul_left, inner_smul_right, e, mul_zero, mul_zero]

theorem unitVec_dense : ⊤ ≤ (Submodule.span ℂ (range F.unitVec)).topologicalClosure := by
  rintro x -
  show x ∈ closure (Submodule.span ℂ (range F.unitVec) : Set F.space)
  rw [closure_subtype]
  refine closure_mono ?_ x.2
  have h : Submodule.span ℂ (range F.vec) ≤ (Submodule.span ℂ (range F.unitVec)).map F.space.subtype := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨F.vecK j, ?_, rfl⟩
    rw [vecK_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact h

/-- **The normalised waves are a Hilbert basis of `K`.** -/
def basis : HilbertBasis ℕ ℂ F.space := HilbertBasis.mk F.unitVec_orthonormal F.unitVec_dense

theorem basis_apply (j : ℕ) : F.basis j = F.unitVec j := by rw [basis, HilbertBasis.coe_mk]

theorem vecK_basis (j : ℕ) : F.vecK j = (‖F.vec j‖ : ℂ) • F.basis j := by rw [basis_apply, vecK_eq]

end WaveFamily

end RH.GravityLaw.Evolution
