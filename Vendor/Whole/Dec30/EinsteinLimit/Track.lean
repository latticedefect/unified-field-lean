import Vendor.Whole.Dec30.EinsteinLimit.Defs
import Vendor.Whole.Dec24.GravityLaw.Root.LatticeFlow

/-!
# A state that nearly solves the Schrödinger equation stays near the exact evolution

* **`track`**: `φ' = −iρ h + R` with `⟪φ, h⟫` real, `y` the exact evolution of `φ(t₀)/‖φ(t₀)‖`; then `y(t)` is within `2 (ε B (t₁ − t₀))^{1/2}/m` of a multiple of `φ(t)`, where `‖R‖ ≤ ε`, `m ≤ ‖φ‖ ≤ B`.
  The lowest energy, which is subtracted in `IsLatticeFlow`, only turns the phase, and no estimate of it is needed.
* `flow_inner`: the overlap of a moving state of the domain with a solution of `IsLatticeFlow`.
* `hasDerivAt_toLp`: a function of the configuration that is differentiable in the time, uniformly in the configuration, is differentiable as a state.

Used by name: `IsLatticeFlow`, `rate`, `eps` (`Root/Wave.lean`), `hasDerivAt_inner_weak` (`Root/LatticeFlow.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace ComplexConjugate ENNReal

section abstract_track

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem inner_self_c (x : H) : ⟪x, x⟫_ℂ = (‖x‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K x

/-- The distance of a unit vector from the line of `x`. -/
theorem dist_line {x y : H} (hx : x ≠ 0) (hy : ‖y‖ = 1) : ‖y - (⟪x, y⟫_ℂ / (‖x‖ : ℂ) ^ 2) • x‖ ^ 2 = (‖x‖ ^ 2 - ‖⟪x, y⟫_ℂ‖ ^ 2) / ‖x‖ ^ 2 := by
  have hx0 : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hx
  have hx1 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have e : ((‖y - (⟪x, y⟫_ℂ / (‖x‖ : ℂ) ^ 2) • x‖ ^ 2 : ℝ) : ℂ) = (((‖x‖ ^ 2 - ‖⟪x, y⟫_ℂ‖ ^ 2) / ‖x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← inner_self_c, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_self_c, inner_self_c, hy, map_div₀, inner_conj_symm, map_pow, Complex.conj_ofReal, ← Complex.conj_mul', inner_conj_symm]
    simp only [Complex.ofReal_one]
    field_simp
    ring
  exact_mod_cast e

theorem track {φ φ' h R y : ℝ → H} {ρ l : ℝ → ℝ} {t₀ t₁ ε B m : ℝ} (hφ : ∀ t ∈ Icc t₀ t₁, HasDerivAt φ (φ' t) t)
    (hR : ∀ t ∈ Icc t₀ t₁, φ' t = -(Complex.I * (ρ t : ℂ)) • h t + R t) (hreal : ∀ t ∈ Icc t₀ t₁, (⟪φ t, h t⟫_ℂ).im = 0)
    (hy : ∀ t ∈ Icc t₀ t₁, HasDerivAt (fun s => ⟪φ s, y s⟫_ℂ) (⟪φ' t, y t⟫_ℂ + -Complex.I * ((ρ t : ℂ) * (⟪h t, y t⟫_ℂ - (l t : ℂ) * ⟪φ t, y t⟫_ℂ))) t)
    (ny : ∀ t, ‖y t‖ = 1) (hε : ∀ t ∈ Icc t₀ t₁, ‖R t‖ ≤ ε) (hB : ∀ t ∈ Icc t₀ t₁, ‖φ t‖ ≤ B) (hm : 0 < m) (hm' : ∀ t ∈ Icc t₀ t₁, m ≤ ‖φ t‖)
    (h0 : y t₀ = ((‖φ t₀‖⁻¹ : ℝ) : ℂ) • φ t₀) {t : ℝ} (ht : t ∈ Icc t₀ t₁) : ∃ α : ℂ, ‖y t - α • φ t‖ ^ 2 ≤ 4 * ε * B * (t₁ - t₀) / m ^ 2 := by
  have ht₀ : t₀ ∈ Icc t₀ t₁ := left_mem_Icc.2 (ht.1.trans ht.2)
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε t₀ ht₀)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t₀ ht₀)
  have d1 : ∀ s ∈ Icc t₀ t₁, HasDerivAt (fun s => ‖φ s‖ ^ 2) (2 * (⟪φ s, R s⟫_ℂ).re) s := fun s hs => by
    have a := (hφ s hs).inner (𝕜 := ℂ) (hφ s hs)
    have b : HasDerivAt (fun s => (⟪φ s, φ s⟫_ℂ).re) (⟪φ s, φ' s⟫_ℂ + ⟪φ' s, φ s⟫_ℂ).re s := by
      exact (Complex.reCLM.hasFDerivAt (x := ⟪φ s, φ s⟫_ℂ)).comp_hasDerivAt s a
    have e : (fun s => (⟪φ s, φ s⟫_ℂ).re) = fun s => ‖φ s‖ ^ 2 := funext fun s => by
      rw [inner_self_c, ← Complex.ofReal_pow]; exact Complex.ofReal_re _
    rw [e] at b
    refine b.congr_deriv ?_
    have c : (⟪φ' s, φ s⟫_ℂ).re = (⟪φ s, φ' s⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
    rw [Complex.add_re, c, hR s hs, inner_add_right, inner_smul_right, Complex.add_re, show (-(Complex.I * (ρ s : ℂ)) * ⟪φ s, h s⟫_ℂ).re = 0 by
      simp [Complex.mul_re, hreal s hs]]
    ring
  have d2 : ∀ s ∈ Icc t₀ t₁, HasDerivAt (fun s => ‖⟪φ s, y s⟫_ℂ‖ ^ 2) (2 * (conj ⟪φ s, y s⟫_ℂ * ⟪R s, y s⟫_ℂ).re) s := fun s hs => by
    have a := hy s hs
    set c := ⟪φ s, y s⟫_ℂ with hc
    have e1 : ⟪φ' s, y s⟫_ℂ + -Complex.I * ((ρ s : ℂ) * (⟪h s, y s⟫_ℂ - (l s : ℂ) * c)) = Complex.I * ((ρ s * l s : ℝ) : ℂ) * c + ⟪R s, y s⟫_ℂ := by
      rw [hR s hs, inner_add_left, inner_smul_left, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    rw [e1] at a
    have b := a.norm_sq
    refine b.congr_deriv ?_
    rw [Complex.inner, ← hc]
    rw [show (Complex.I * ((ρ s * l s : ℝ) : ℂ) * c + ⟪R s, y s⟫_ℂ) * conj c = Complex.I * (((ρ s * l s) * Complex.normSq c : ℝ) : ℂ) + conj c * ⟪R s, y s⟫_ℂ by
      rw [Complex.ofReal_mul (ρ s * l s), Complex.normSq_eq_conj_mul_self]; ring, Complex.add_re]
    simp
  set f : ℝ → ℝ := fun s => ‖φ s‖ ^ 2 - ‖⟪φ s, y s⟫_ℂ‖ ^ 2 with hf
  have hanti : AntitoneOn (fun s => f s - 4 * ε * B * s) (Icc t₀ t₁) := by
    have d3 : ∀ s ∈ Icc t₀ t₁, HasDerivAt (fun s => f s - 4 * ε * B * s) (2 * (⟪φ s, R s⟫_ℂ).re - 2 * (conj ⟪φ s, y s⟫_ℂ * ⟪R s, y s⟫_ℂ).re - 4 * ε * B) s := fun s hs =>
      (((d1 s hs).sub (d2 s hs)).sub ((hasDerivAt_id s).const_mul (4 * ε * B))).congr_deriv (by ring)
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun s hs => (d3 s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d3 s (interior_subset hs)).differentiableAt.differentiableWithinAt) fun s hs => ?_
    have hs := interior_subset hs
    rw [(d3 s hs).deriv]
    have a1 : |(⟪φ s, R s⟫_ℂ).re| ≤ B * ε := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (mul_le_mul (hB s hs) (hε s hs) (norm_nonneg _) hB0))
    have a2 : |(conj ⟪φ s, y s⟫_ℂ * ⟪R s, y s⟫_ℂ).re| ≤ B * ε := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, RCLike.norm_conj]
      refine mul_le_mul ((norm_inner_le_norm _ _).trans ?_) ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _) hB0
      · rw [ny, mul_one]; exact hB s hs
      · rw [ny, mul_one]; exact hε s hs
    linarith [(abs_le.1 a1).2, (abs_le.1 a2).1]
  have hne : φ t₀ ≠ 0 := norm_pos_iff.1 (hm.trans_le (hm' _ ht₀))
  have f0 : f t₀ = 0 := by
    have hn : (‖φ t₀‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hne
    have : ⟪φ t₀, y t₀⟫_ℂ = (‖φ t₀‖ : ℂ) := by
      rw [h0, inner_smul_right, inner_self_c]
      push_cast
      field_simp
    rw [hf]; simp only [this, Complex.norm_real, norm_norm, sub_self]
  have f1 : f t ≤ 4 * ε * B * (t₁ - t₀) := by
    have a := hanti ht₀ ht ht.1
    simp only [f0] at a
    have : 4 * ε * B * (t - t₀) ≤ 4 * ε * B * (t₁ - t₀) := mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by positivity)
    linarith
  have hnt : φ t ≠ 0 := norm_pos_iff.1 (hm.trans_le (hm' _ ht))
  refine ⟨⟪φ t, y t⟫_ℂ / (‖φ t‖ : ℂ) ^ 2, ?_⟩
  rw [dist_line hnt (ny t)]
  have f2 : 0 ≤ 4 * ε * B * (t₁ - t₀) := mul_nonneg (by positivity) (by linarith [ht.1, ht.2])
  exact div_le_div₀ f2 f1 (by positivity) (pow_le_pow_left₀ hm.le (hm' _ ht) 2)

end abstract_track

/-! ## The lattice -/

section lattice

variable {κ : Type*} {T : WaveSystem κ} {L : ℝ} {g c : ℕ → ℝ → ℝ} {n : ℕ} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}

/-- The overlap of a moving state of the core with a solution. -/
theorem flow_inner (hV : IsLatticeFlow T L g c n V) {φ : ℝ → HN (n + 1)} {φ' : HN (n + 1)} {t s : ℝ} (hφ : HasDerivAt φ φ' t) (F : Core (n + 1)) (hF : φ t = cv none F)
    (x : HN (n + 1)) {h : HN (n + 1)} (hh : ∀ hd, ham T (n + 1) (eps_nonneg g n t) ⟨cv none F, hd⟩ = h) :
    HasDerivAt (fun r => ⟪φ r, V r s x⟫_ℂ) (⟪φ', V t s x⟫_ℂ + -Complex.I * ((rate L g c n t : ℂ) * (⟪h, V t s x⟫_ℂ - (lamN T (n + 1) 0 (eps g n t) : ℂ) * ⟪φ t, V t s x⟫_ℂ))) t := by
  obtain ⟨hd, -⟩ := ham_core T (n + 1) le_rfl F
  obtain ⟨h', e⟩ := hV.schrodinger s x ⟨cv none F, hd⟩ t
  have h2 := hh h'
  rw [h2] at e
  refine hasDerivAt_inner_weak hφ (hV.continuous s x).continuousAt ?_
  rw [hF]
  exact e

end lattice

/-- **A function of the configuration that is differentiable in the time, uniformly in the configuration, is differentiable as a state.** -/
theorem hasDerivAt_toLp {N : ℕ} {F : ℝ → (Fin N → UpperHalfPlane) → ℂ} {F' : (Fin N → UpperHalfPlane) → ℂ} {t₀ : ℝ} (hm : ∀ t, MemLp (F t) 2 (muN N)) (hm' : MemLp F' 2 (muN N))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 t₀, ∀ z, ‖F t z - F t₀ z - ((t - t₀ : ℝ) : ℂ) * F' z‖ ≤ ε * |t - t₀|) :
    HasDerivAt (fun t => ((hm t).toLp (F t) : HN N)) (hm'.toLp F') t₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set M : ℝ := ((muN N) univ ^ (1 / (2 : ℝ))).toReal with hM
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hfin : (muN N) univ ^ (1 / (2 : ℝ)) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  filter_upwards [h (ε / (M + 1)) (by positivity)] with t ht
  have e : ((hm t).toLp (F t) : HN N) - (hm t₀).toLp (F t₀) - (t - t₀) • hm'.toLp F' =
      (((hm t).sub (hm t₀)).sub (hm'.const_mul ((t - t₀ : ℝ) : ℂ))).toLp (fun z => F t z - F t₀ z - ((t - t₀ : ℝ) : ℂ) * F' z) := by
    rw [← MemLp.toLp_sub, RCLike.real_smul_eq_coe_smul (K := ℂ), ← MemLp.toLp_const_smul, ← MemLp.toLp_sub]
    rfl
  rw [e, Lp.norm_toLp]
  have b := eLpNorm_le_of_ae_bound (p := 2) (μ := muN N) (ae_of_all _ ht)
  refine (ENNReal.toReal_mono ?_ b).trans ?_
  · exact ENNReal.mul_ne_top (by simpa using hfin) ENNReal.ofReal_ne_top
  · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Real.norm_eq_abs]
    have : ((muN N) univ ^ (ENNReal.toReal 2)⁻¹).toReal = M := by rw [hM]; norm_num
    rw [this]
    calc M * (ε / (M + 1) * |t - t₀|) = ε * (M / (M + 1)) * |t - t₀| := by ring
      _ ≤ ε * 1 * |t - t₀| := by gcongr; exact div_le_one_of_le₀ (by linarith) (by positivity)
      _ = _ := by ring

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.track
#print axioms RH.GravityLaw.EinsteinLimit.flow_inner
#print axioms RH.GravityLaw.EinsteinLimit.hasDerivAt_toLp
