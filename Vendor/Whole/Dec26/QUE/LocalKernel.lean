import Vendor.Whole.Dec24.GravityLaw.ClassicalLimit.HSide
import Vendor.Whole.Dec26.QUE.TwistedPretrace

/-!
# Quantum unique ergodicity, fourth piece: the kernel tuned to a wave, and its local Weyl size

Tom 2026-12-26: "Localised kernel", "Build a kernel tuned to the wave's spectral parameter, with its local Weyl size; skip
counting".

The tree's trace formula (`ClassicalLimit/HSide.lean`, `AbelInv.lean`) turns a test function `g` of class `GT` (even, `C⁴`,
vanishing from `δ` on) into a point-pair kernel `k = kinv g` vanishing from `R_δ = 4 sinh²(δ/2)` on, whose Selberg transform on
the critical line is the cosine transform: `hsel k (½ + ir) = hh g r` (`GT.hsel_kinv`). Two things are added here.

* **The kernel at the origin is the local Weyl density** (`kinv_zero_spec`): `k(0) = (1/4π) ∫ hh g r · r tanh(πr) dr`, from the
  tree's `kinv_zero`, `parseval_sin` and `KA` (`∫₀^∞ sin(rt)/sinh(t/2) dt = π tanh(πr)`).
* **The convolution square** `g ∗ g` (`csq`) is again a test function, of support `2δ` (`gt_csq`), with transform
  `hh (g ∗ g) = (hh g)²` (`hh_csq`): its kernel has Selberg transform `|h|²`.

The tuned kernel and its size:

* **`tuned φ T`**, `u ↦ cos(Tu) φ(u)`, has transform `(hh φ(r − T) + hh φ(r + T))/2` (`hh_tuned`). For `φ ≥ 0` supported in
  `[−δ, δ]`, `δ ≤ 1`, `hh φ ξ ≥ (∫ φ)/2` on `|ξ| ≤ 1` (`hh_ge`), and the decay of `hh φ` gives **`tuned_lower`**: there is `T₀` with
  `hh (tuned φ T) r ≥ (∫ φ)/8` whenever `T ≥ T₀` and `|r − T| ≤ 1`; **`hsel_tuned_lower`**: `|h(s_j)| ≥ (∫ φ)/8` for every wave
  with `||Im s_j| − T| ≤ 1`.
* **`weyl_size`**: the kernel `k₂` of `g_T ∗ g_T` has `k₂(0) ≤ A + B|T|`, with `A`, `B` depending on `φ` alone: `T` is the local
  Weyl size.
* **`norm_kvec_sq`**, the local Weyl identity: at a point `a` of the table whose `ε`-ball lies in the table, with `R_{2δ} ≤ ε²`,
  the tree's `pretrace_point` for `k₂` gives `‖v_a‖² = Σ_j |h(s_j)|² |ψ_j(a)|² = k₂(0)`; **`norm_kvec_smul`**: `‖v_{g a}‖ = ‖v_a‖`
  for `g` in the reflection group.
* **`local_weyl_table`**, the local Weyl bound: for every `ε > 0` there are `C`, `T₀` with `|ψ_j(a)|² ≤ C |Im s_j|` for every wave
  with `|Im s_j| ≥ T₀` and every point `a` at distance `ε` from the walls (`‖ψ_j‖_∞ ≪ λ_j^{1/4}` there, with
  `exists_profile` the explicit bump).
* **`amplified_tuned`**: with the tuned kernel, `((∫ φ)/8)² (Σ_{p ∈ P} p/4)² |ψ_j(z)|² ≤ ‖A‖²` for every wave with
  `||Im s_j| − T| ≤ 1`, `A` the Bourgain–Lindenstrauss amplifier of `TwistedPretrace.lean`.

What the ball bound still needs, not here (Tom: "skip counting"): the count of Hecke returns near a point. Standard axioms.
-/

set_option autoImplicit false

noncomputable section

namespace RH.QUE

open scoped ComplexConjugate Real
open UpperHalfPlane MeasureTheory Set Filter RH.BilliardBound RH.GravityLaw.ClassicalLimit RH.GravityLaw.WaveBasis

variable {g φ : ℝ → ℝ} {δ : ℝ}

/-! ## The kernel at the origin, spectrally -/

/-- **The kernel at the origin is the local Weyl density**: `k(0) = (1/4π) ∫ hh g r · r tanh(πr) dr`. -/
theorem kinv_zero_spec (h : GT g δ) :
    (Integrable fun r => hh g r * (r * Real.tanh (π * r))) ∧
      kinv g 0 = 1 / (4 * π) * ∫ r, hh g r * (r * Real.tanh (π * r)) := by
  have hc := continuous_hh h.integrable
  obtain ⟨hi0, hi2⟩ := h.hh_integrable
  have hinv := inversion h.smooth.continuous h.even h.integrable hi0
  have hinvd := inversion_deriv hinv hc hi0 hi2
  obtain ⟨a1, -, a3⟩ := parseval_sin (m := fun t => 1 / Real.sinh (t / 2)) hinvd hc hi2 KA.1 (by fun_prop)
  simp only [KA.2] at a1 a3
  have hp := Real.pi_pos
  have e1 : ∀ r, hh g r * (r * (π * Real.tanh (π * r))) = π * (hh g r * (r * Real.tanh (π * r))) := fun r => by ring
  simp_rw [e1] at a1 a3
  rw [integral_const_mul] at a3
  refine ⟨(a1.const_mul (1 / π)).congr (ae_of_all _ fun r => by simp only; field_simp), ?_⟩
  have e : ∀ t, deriv g t / Real.sinh (t / 2) = deriv g t * (1 / Real.sinh (t / 2)) := fun t => by rw [mul_one_div]
  rw [h.kinv_zero]; simp_rw [e]; rw [a3]
  field_simp; ring

/-! ## The convolution square -/

/-- The convolution square `(g ∗ g)(u) = ∫ g(v) g(u − v) dv`. -/
def csq (g : ℝ → ℝ) (u : ℝ) : ℝ := ∫ v, g v * g (u - v)

theorem csq_eq_convolution (g : ℝ → ℝ) : csq g = convolution g g (ContinuousLinearMap.mul ℝ ℝ) volume := by
  funext u; simp [csq, convolution_def]

/-- `g ∗ g` is a test function, of support `2δ`. -/
theorem gt_csq (h : GT g δ) : GT (csq g) (2 * δ) where
  pos := by linarith [h.pos]
  even u := by
    unfold csq
    rw [← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only
    rw [h.even, show -u - -v = -(u - v) by ring, h.even]
  smooth := by
    rw [csq_eq_convolution]
    exact h.compact.contDiff_convolution_right (L := ContinuousLinearMap.mul ℝ ℝ) (n := 4) h.integrable.locallyIntegrable
      h.smooth
  zero u hu := by
    unfold csq
    refine integral_eq_zero_of_ae (ae_of_all _ fun v => ?_)
    show g v * g (u - v) = 0
    rcases le_or_gt δ |v| with hv | hv
    · rw [h.zero v hv, zero_mul]
    · have := abs_sub_abs_le_abs_sub u v
      rw [h.zero (u - v) (by linarith), mul_zero]

/-- **The transform of the convolution square is the square of the transform.** -/
theorem hh_csq (h : GT g δ) (r : ℝ) : hh (csq g) r = hh g r ^ 2 := by
  have hi := h.integrable
  have hP : Integrable (fun p : ℝ × ℝ => g p.2 * g (p.1 - p.2) * Real.cos (r * p.1)) (volume.prod volume) := by
    have h1 := hi.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hi (μ := volume) (ν := volume)
    simp only [ContinuousLinearMap.mul_apply'] at h1
    exact h1.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hbs : Integrable fun t => g t * Real.sin (r * t) :=
    hi.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)
  have hbc : Integrable fun t => g t * Real.cos (r * t) :=
    hi.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hodd : ∫ w, g w * Real.sin (r * w) = 0 := by
    have h1 := integral_neg_eq_self (fun t => g t * Real.sin (r * t)) volume
    have h2 : ∀ t, g (-t) * Real.sin (r * -t) = -(g t * Real.sin (r * t)) := fun t => by
      rw [h.even, mul_neg, Real.sin_neg]; ring
    simp_rw [h2, integral_neg] at h1
    linarith
  have hin : ∀ v, ∫ u, g (u - v) * Real.cos (r * u) = Real.cos (r * v) * hh g r := fun v => by
    have e1 : ∫ u, g (u - v) * Real.cos (r * u) = ∫ w, g w * Real.cos (r * (w + v)) := by
      have := integral_sub_right_eq_self (fun w => g w * Real.cos (r * (w + v))) v (μ := volume)
      simp only [sub_add_cancel] at this
      exact this
    rw [e1]
    have e2 : ∀ w, g w * Real.cos (r * (w + v)) =
        Real.cos (r * v) * (g w * Real.cos (r * w)) - Real.sin (r * v) * (g w * Real.sin (r * w)) := fun w => by
      rw [mul_add, Real.cos_add]; ring
    simp_rw [e2]
    rw [integral_sub (hbc.const_mul _) (hbs.const_mul _), integral_const_mul, integral_const_mul, hodd, hh]; ring
  have e3 : hh (csq g) r = ∫ u, ∫ v, g v * g (u - v) * Real.cos (r * u) := by
    unfold hh csq
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only
    rw [integral_mul_const]
  rw [e3, integral_integral_swap (f := fun u v => g v * g (u - v) * Real.cos (r * u)) hP]
  have e4 : ∀ v, ∫ u, g v * g (u - v) * Real.cos (r * u) = g v * Real.cos (r * v) * hh g r := fun v => by
    simp_rw [mul_assoc]; rw [integral_const_mul, hin]
  simp_rw [e4]
  rw [integral_mul_const]
  show hh g r * hh g r = hh g r ^ 2
  ring

/-! ## The profile tuned to `T` -/

/-- The profile tuned to the spectral parameter `T`: `u ↦ cos(Tu) φ(u)`. -/
def tuned (φ : ℝ → ℝ) (T : ℝ) (u : ℝ) : ℝ := Real.cos (T * u) * φ u

theorem gt_tuned (h : GT φ δ) (T : ℝ) : GT (tuned φ T) δ where
  pos := h.pos
  even u := by simp only [tuned]; rw [mul_neg, Real.cos_neg, h.even]
  smooth := (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).mul h.smooth
  zero u hu := by simp only [tuned]; rw [h.zero u hu, mul_zero]

theorem integrable_mul_cos (h : GT φ δ) (a : ℝ) : Integrable fun t => φ t * Real.cos (a * t) :=
  h.integrable.mul_bdd (c := 1) (by fun_prop) (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

/-- The transform of the tuned profile is the transform of `φ` moved to `±T`. -/
theorem hh_tuned (h : GT φ δ) (T r : ℝ) : hh (tuned φ T) r = (hh φ (r - T) + hh φ (r + T)) / 2 := by
  unfold hh tuned
  have e : ∀ t, Real.cos (T * t) * φ t * Real.cos (r * t) =
      (φ t * Real.cos ((r - T) * t) + φ t * Real.cos ((r + T) * t)) / 2 := fun t => by
    have := Real.two_mul_cos_mul_cos (r * t) (T * t)
    rw [sub_mul, add_mul]
    linear_combination (φ t / 2) * this
  simp_rw [e]
  rw [integral_div, integral_add (integrable_mul_cos h _) (integrable_mul_cos h _)]

/-- For `φ ≥ 0` supported in `[−δ, δ]`, `δ ≤ 1`: `hh φ ξ ≥ (∫ φ)/2` on `|ξ| ≤ 1`. -/
theorem hh_ge (h : GT φ δ) (hδ : δ ≤ 1) (hφ : ∀ t, 0 ≤ φ t) {ξ : ℝ} (hξ : |ξ| ≤ 1) : (∫ t, φ t) / 2 ≤ hh φ ξ := by
  unfold hh
  rw [← integral_div]
  refine integral_mono (h.integrable.div_const 2) (integrable_mul_cos h ξ) fun t => ?_
  simp only
  rcases le_or_gt δ |t| with ht | ht
  · rw [h.zero t ht]; simp
  · have h1 : |ξ * t| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg ξ, abs_nonneg t]
    have h2 : 1 / 2 ≤ Real.cos (ξ * t) := by
      have h3 := Real.one_sub_sq_div_two_le_cos (x := ξ * t)
      have h4 : (ξ * t) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (ξ * t)]
      linarith
    have := hφ t
    nlinarith

/-- **The tuned profile is large near `T`**: there is `T₀` with `hh (tuned φ T) r ≥ (∫ φ)/8` whenever `T ≥ T₀` and
`|r − T| ≤ 1`. -/
theorem tuned_lower (h : GT φ δ) (hδ : δ ≤ 1) (hφ : ∀ t, 0 ≤ φ t) (hI : 0 < ∫ t, φ t) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T r : ℝ, T₀ ≤ T → |r - T| ≤ 1 → (∫ t, φ t) / 8 ≤ hh (tuned φ T) r := by
  obtain ⟨C, hC0, hC⟩ := h.decay
  set I := ∫ t, φ t with hIdef
  refine ⟨max 1 (4 * C / I), le_max_left _ _, fun T r hT hr => ?_⟩
  have hT1 : 1 ≤ T := (le_max_left _ _).trans hT
  have hTC : 4 * C / I ≤ T := (le_max_right _ _).trans hT
  rw [hh_tuned h]
  have h1 : I / 2 ≤ hh φ (r - T) := hh_ge h hδ hφ hr
  -- the far bump is small
  have hrT : T ≤ r + T := by have := (abs_le.1 hr).1; linarith
  have h2 : |hh φ (r + T)| ≤ I / 4 := by
    have hX : 0 < 1 + (r + T) ^ 4 := by positivity
    have h3 : r + T ≤ (r + T) ^ 4 := le_self_pow₀ (hT1.trans hrT) (by norm_num)
    have h4 : 4 * C ≤ I * (1 + (r + T) ^ 4) := by
      rw [div_le_iff₀ hI] at hTC
      nlinarith
    refine le_of_mul_le_mul_right ((hC (r + T)).trans ?_) hX
    linarith
  have h5 := neg_abs_le (hh φ (r + T))
  linarith

/-! ## The local Weyl size of the tuned kernel -/

theorem mul_tanh_le (r : ℝ) : 0 ≤ r * Real.tanh (π * r) ∧ r * Real.tanh (π * r) ≤ |r| := by
  have key : ∀ x : ℝ, 0 ≤ x → 0 ≤ x * Real.tanh (π * x) ∧ x * Real.tanh (π * x) ≤ x := fun x hx => by
    have h1 : 0 ≤ Real.tanh (π * x) := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.2 (by positivity)) (Real.cosh_pos _).le
    have h2 := Real.tanh_lt_one (π * x)
    exact ⟨mul_nonneg hx h1, by nlinarith⟩
  rcases le_or_gt 0 r with hr | hr
  · rw [abs_of_nonneg hr]; exact key r hr
  · have e : r * Real.tanh (π * r) = -r * Real.tanh (π * -r) := by rw [mul_neg, Real.tanh_neg]; ring
    rw [abs_of_neg hr, e]; exact key (-r) (by linarith)

/-- **The local Weyl size**: the kernel `k₂` of `g_T ∗ g_T` has `k₂(0) ≤ A + B |T|`, with `A`, `B` depending on `φ` alone. -/
theorem weyl_size (h : GT φ δ) : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ T : ℝ, kinv (csq (tuned φ T)) 0 ≤ A + B * |T| := by
  have hc := continuous_hh h.integrable
  obtain ⟨hi0, hi2⟩ := h.hh_integrable
  set M := ∫ t, |φ t| with hMdef
  have haM : ∀ ξ, |hh φ ξ| ≤ M := fun ξ => abs_hh_le h.integrable ξ
  have hM0 : 0 ≤ M := integral_nonneg fun t => abs_nonneg _
  have hsqM : ∀ ξ, hh φ ξ ^ 2 ≤ M * |hh φ ξ| := fun ξ => by
    rw [← sq_abs]; nlinarith [haM ξ, abs_nonneg (hh φ ξ)]
  have hF1 : Integrable fun ξ => hh φ ξ ^ 2 * |ξ| := by
    refine Integrable.mono' ((hi0.abs.add hi2.abs).const_mul M) ((hc.pow 2).mul continuous_abs).aestronglyMeasurable
      (ae_of_all _ fun ξ => ?_)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_abs, abs_mul, abs_of_nonneg (sq_nonneg ξ)]
    have h1 : |ξ| ≤ 1 + ξ ^ 2 := by nlinarith [sq_abs ξ, sq_nonneg (|ξ| - 1)]
    calc hh φ ξ ^ 2 * |ξ| ≤ M * |hh φ ξ| * (1 + ξ ^ 2) := mul_le_mul (hsqM ξ) h1 (abs_nonneg _) (by positivity)
      _ = M * (|hh φ ξ| + |hh φ ξ| * ξ ^ 2) := by ring
  have hF2 : Integrable fun ξ => hh φ ξ ^ 2 :=
    Integrable.mono' (hi0.abs.const_mul M) (hc.pow 2).aestronglyMeasurable (ae_of_all _ fun ξ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hsqM ξ)
  set A := 1 / (4 * π) * ∫ ξ, hh φ ξ ^ 2 * |ξ| with hA
  set B := 1 / (4 * π) * ∫ ξ, hh φ ξ ^ 2 with hB
  have hp := Real.pi_pos
  refine ⟨A, B, by positivity, by positivity, fun T => ?_⟩
  set F : ℝ → ℝ := fun ξ => hh φ ξ ^ 2 * (|ξ| + |T|) with hF
  have hFi : Integrable F := (hF1.add (hF2.mul_const |T|)).congr (ae_of_all _ fun ξ => by simp only [hF, Pi.add_apply]; ring)
  have hFint : ∫ ξ, F ξ = (∫ ξ, hh φ ξ ^ 2 * |ξ|) + (∫ ξ, hh φ ξ ^ 2) * |T| := by
    rw [← integral_mul_const, ← integral_add hF1 (hF2.mul_const _)]
    exact integral_congr_ae (ae_of_all _ fun ξ => by simp only [hF]; ring)
  have hG := gt_tuned h T
  obtain ⟨hs1, hs2⟩ := kinv_zero_spec (gt_csq hG)
  simp_rw [hh_csq hG] at hs1 hs2
  -- pointwise
  have hpt : ∀ r, hh (tuned φ T) r ^ 2 * (r * Real.tanh (π * r)) ≤ (F (r - T) + F (r + T)) / 2 := fun r => by
    rw [hh_tuned h]
    set x := hh φ (r - T)
    set y := hh φ (r + T)
    have hsq : ((x + y) / 2) ^ 2 ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
    have ht := mul_tanh_le r
    have ha1 : |r| ≤ |r - T| + |T| := by have := abs_add_le (r - T) T; simpa only [sub_add_cancel] using this
    have ha2 : |r| ≤ |r + T| + |T| := by have := abs_add_le (r + T) (-T); simpa only [add_neg_cancel_right, abs_neg] using this
    calc ((x + y) / 2) ^ 2 * (r * Real.tanh (π * r)) ≤ (x ^ 2 + y ^ 2) / 2 * |r| := mul_le_mul hsq ht.2 ht.1 (by positivity)
      _ = (x ^ 2 * |r| + y ^ 2 * |r|) / 2 := by ring
      _ ≤ (x ^ 2 * (|r - T| + |T|) + y ^ 2 * (|r + T| + |T|)) / 2 := by gcongr
      _ = (F (r - T) + F (r + T)) / 2 := by simp only [hF, x, y]
  have hmono := integral_mono hs1 (((hFi.comp_sub_right T).add (hFi.comp_add_right T)).div_const 2) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_div, integral_add (hFi.comp_sub_right T) (hFi.comp_add_right T), integral_sub_right_eq_self F T,
    integral_add_right_eq_self F T, hFint] at hmono
  rw [hs2, hA, hB]
  have h4 : 0 < 1 / (4 * π) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hmono h4.le]

/-! ## The local Weyl identity -/

variable {b : HilbertBasis ℕ ℂ H} {ψ : ℕ → ℂ → ℂ} {s : ℕ → ℂ} {lam : ℕ → ℕ → ℂ}

/-- Parseval for the kernel vector: `‖v_a‖² = Σ_j |h(s_j)|² |ψ_j(a)|²`. -/
theorem hasSum_norm_kvec (hb : IsWaveBasis b ψ s lam) {k : ℝ → ℝ} {R : ℝ} (hk : Prf k R) (a : ℍ) :
    HasSum (fun j => ‖hsel k (s j)‖ ^ 2 * ‖ψ j a‖ ^ 2) (‖kvec hb hk a‖ ^ 2) := by
  have h := hasSum_kvec hb hk a a
  rw [inner_self_real] at h
  have e : ∀ j, ((‖hsel k (s j)‖ ^ 2 : ℝ) : ℂ) * ψ j a * conj (ψ j a) = ((‖hsel k (s j)‖ ^ 2 * ‖ψ j a‖ ^ 2 : ℝ) : ℂ) :=
    fun j => by rw [mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  simp_rw [e] at h
  exact Complex.hasSum_ofReal.mp h

/-- The kernel vector has the same size at every point of an orbit of the reflection group. -/
theorem norm_kvec_smul (hb : IsWaveBasis b ψ s lam) {k : ℝ → ℝ} {R : ℝ} (hk : Prf k R) (g : RH.BilliardBound.W) (a : ℍ) :
    ‖kvec hb hk (g • a)‖ = ‖kvec hb hk a‖ := by
  have h1 := hasSum_norm_kvec hb hk (g • a)
  have e : ∀ j, ‖ψ j ((g • a : ℍ) : ℂ)‖ = ‖ψ j a‖ := fun j => by
    have := (hb j).wave.oddW g a
    simp only at this
    rw [this, norm_mul, norm_chi, one_mul]
  simp_rw [e] at h1
  have h2 := (hasSum_norm_kvec hb hk a).unique h1
  exact ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2).symm

/-- **The local Weyl identity**: at a point `a` of the table whose `ε`-ball lies in the table, with `R_{2δ} ≤ ε²`,
`‖v_a‖² = Σ_j |hh g(Im s_j)|² |ψ_j(a)|² = k₂(0)`, `k₂` the kernel of `g ∗ g`. -/
theorem norm_kvec_sq (hb : IsWaveBasis b ψ s lam) (h : GT g δ) {a : ℍ} {ε : ℝ} (hε : 0 < ε)
    (hball : Metric.ball a ε ⊆ tile) (hR : Rg (2 * δ) ≤ ε ^ 2) : ‖kvec hb h.kinv_prf a‖ ^ 2 = kinv (csq g) 0 := by
  have ha : a ∈ tile := hball (Metric.mem_ball_self hε)
  have h2 := gt_csq h
  have hk2 := h2.kinv_prf
  have hS := hasSum_norm_kvec hb h.kinv_prf a
  have e1 : ∀ j, ‖hsel (kinv g) (s j)‖ ^ 2 = hh (csq g) (s j).im := fun j => by
    rw [h.hsel_kinv (hb j).wave.half, Complex.norm_real, Real.norm_eq_abs, sq_abs, hh_csq h]
  have e2 : ∀ j, hsel (kinv (csq g)) (s j) = ((hh (csq g) (s j).im : ℝ) : ℂ) := fun j => h2.hsel_kinv (hb j).wave.half
  simp_rw [e1] at hS
  have hsum : Summable fun j => ‖hsel (kinv (csq g)) (s j)‖ * ‖ψ j a‖ ^ 2 := by
    refine hS.summable.congr fun j => ?_
    rw [e2, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by rw [hh_csq h]; positivity)]
  have hpt := pretrace_point hb hk2 ha hsum
  have hfo : fo (fun w => (kinv (csq g) (uu a w) : ℂ)) a = (kinv (csq g) 0 : ℂ) := by
    rw [fo, tsum_eq_single 1 fun g' hg' => ?_]
    · rw [chi_one, one_smul, uu_self]; simp
    · have hout : g' • a ∉ tile := fun hin => hg' (eq_one_of_mem_tile ha hin)
      have hd : ε ≤ dist (g' • a) a := by
        by_contra hlt
        push Not at hlt
        exact hout (hball (Metric.mem_ball.2 hlt))
      have hu : Rg (2 * δ) ≤ uu a ((g' • a : ℍ) : ℂ) := by
        refine hR.trans ((pow_le_pow_left₀ hε.le hd 2).trans ?_)
        rw [dist_comm]; exact sq_dist_le_uu a (g' • a)
      rw [hk2.zero _ hu]; simp
  rw [hfo] at hpt
  have hL : ∑' j, conj (hsel (kinv (csq g)) (s j)) * ((‖ψ j a‖ ^ 2 : ℝ) : ℂ) = ((‖kvec hb h.kinv_prf a‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [e2, Complex.conj_ofReal]
    rw [← hS.tsum_eq, Complex.ofReal_tsum]
    refine tsum_congr fun j => ?_
    push_cast; ring
  rw [hL] at hpt
  exact_mod_cast hpt

/-! ## The tuned kernel on the waves -/

theorem hh_tuned_abs (T r : ℝ) : hh (tuned φ T) r = hh (tuned φ T) |r| := by
  rcases abs_choice r with hr | hr <;> rw [hr]
  rw [hh_even]

/-- **The tuned kernel is large on the waves near `T`**: `|h(s_j)| ≥ (∫ φ)/8` when `T ≥ T₀` and `||Im s_j| − T| ≤ 1`. -/
theorem hsel_tuned_lower (hb : IsWaveBasis b ψ s lam) (h : GT φ δ) (hδ : δ ≤ 1) (hφ : ∀ t, 0 ≤ φ t)
    (hI : 0 < ∫ t, φ t) : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T → ∀ j, |(|(s j).im|) - T| ≤ 1 →
      (∫ t, φ t) / 8 ≤ ‖hsel (kinv (tuned φ T)) (s j)‖ := by
  obtain ⟨T₀, hT₀, hlow⟩ := tuned_lower h hδ hφ hI
  refine ⟨T₀, hT₀, fun T hT j hj => ?_⟩
  rw [(gt_tuned h T).hsel_kinv (hb j).wave.half, Complex.norm_real, Real.norm_eq_abs, hh_tuned_abs]
  exact (hlow T _ hT hj).trans (le_abs_self _)

/-- The local Weyl bound for a profile `φ`, at every point at distance `ε` from the walls with `R_{2δ} ≤ ε²`. -/
theorem local_weyl (hb : IsWaveBasis b ψ s lam) (h : GT φ δ) (hδ : δ ≤ 1) (hφ : ∀ t, 0 ≤ φ t) (hI : 0 < ∫ t, φ t) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ 1 ≤ T₀ ∧ ∀ (a : ℍ) (ε : ℝ), 0 < ε → Metric.ball a ε ⊆ tile → Rg (2 * δ) ≤ ε ^ 2 →
      ∀ j, T₀ ≤ |(s j).im| → ‖ψ j a‖ ^ 2 ≤ C * |(s j).im| := by
  obtain ⟨T₀, hT₀, hlow⟩ := hsel_tuned_lower hb h hδ hφ hI
  obtain ⟨A, B, hA, hB, hW⟩ := weyl_size h
  set I := ∫ t, φ t with hIdef
  refine ⟨64 / I ^ 2 * (A + B), T₀, by positivity, hT₀, fun a ε hε hball hR j hj => ?_⟩
  set T := |(s j).im| with hTdef
  have hT1 : 1 ≤ T := hT₀.trans hj
  have hG := gt_tuned h T
  have h1 := le_hasSum (hasSum_norm_kvec hb hG.kinv_prf a) j fun i _ => by positivity
  rw [norm_kvec_sq hb hG hε hball hR] at h1
  have h2 := hlow T hj j (by rw [sub_self, abs_zero]; norm_num)
  have h3 : (I / 8) ^ 2 * ‖ψ j a‖ ^ 2 ≤ kinv (csq (tuned φ T)) 0 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 2) (by positivity)).trans h1
  have h4 := hW T
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ T)] at h4
  have h5 : A + B * T ≤ (A + B) * T := by nlinarith
  have hI8 : 0 < (I / 8) ^ 2 := by positivity
  calc ‖ψ j a‖ ^ 2 = ((I / 8) ^ 2 * ‖ψ j a‖ ^ 2) / (I / 8) ^ 2 := by field_simp
    _ ≤ ((A + B) * T) / (I / 8) ^ 2 := div_le_div_of_nonneg_right (by linarith) hI8.le
    _ = 64 / I ^ 2 * (A + B) * T := by field_simp; ring

/-- An explicit profile: the smooth bump of radius `δ` centred at `0`. -/
theorem exists_profile {δ : ℝ} (hδ : 0 < δ) : ∃ φ : ℝ → ℝ, GT φ δ ∧ (∀ t, 0 ≤ φ t) ∧ 0 < ∫ t, φ t := by
  let f : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  refine ⟨fun u => f u, ⟨hδ, fun t => f.neg t, f.contDiff, fun t ht => ?_⟩, fun t => f.nonneg, f.integral_pos⟩
  exact f.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact ht)

/-- **The local Weyl bound on the table**: for every `ε > 0` there are `C`, `T₀` with `|ψ_j(a)|² ≤ C |Im s_j|` for every wave
with `|Im s_j| ≥ T₀` and every point `a` whose `ε`-ball lies in the table: `‖ψ_j‖_∞ ≪ λ_j^{1/4}` away from the walls. -/
theorem local_weyl_table (hb : IsWaveBasis b ψ s lam) {ε : ℝ} (hε : 0 < ε) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ a : ℍ, Metric.ball a ε ⊆ tile → ∀ j, T₀ ≤ |(s j).im| → ‖ψ j a‖ ^ 2 ≤ C * |(s j).im| := by
  set δ := min (1 / 2 : ℝ) (Real.arsinh (ε / 2)) with hδdef
  have hδ0 : 0 < δ := lt_min (by norm_num) (Real.arsinh_pos_iff.2 (by positivity))
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hR : Rg (2 * δ) ≤ ε ^ 2 := by
    rw [Rg, show 2 * δ / 2 = δ by ring]
    have h1 : Real.sinh δ ≤ ε / 2 := by
      calc Real.sinh δ ≤ Real.sinh (Real.arsinh (ε / 2)) := Real.sinh_le_sinh.2 (min_le_right _ _)
        _ = ε / 2 := Real.sinh_arsinh _
    have h2 : 0 ≤ Real.sinh δ := Real.sinh_nonneg_iff.2 hδ0.le
    nlinarith
  obtain ⟨φ, hφ, hφ0, hI⟩ := exists_profile hδ0
  obtain ⟨C, T₀, hC, -, hmain⟩ := local_weyl hb hφ hδ1 hφ0 hI
  exact ⟨C, T₀, hC, fun a hball j hj => hmain a ε hε hball hR j hj⟩

/-! ## The amplified inequality with the tuned kernel -/

/-- **The amplified inequality with the tuned kernel**: for `T ≥ T₀`, every set of primes `P` and every wave with
`||Im s_j| − T| ≤ 1`, `((∫ φ)/8)² (Σ_{p ∈ P} p/4)² |ψ_j(z)|² ≤ ‖A‖²`, `A` the amplifier tuned to `j`. -/
theorem amplified_tuned (hb : IsWaveBasis b ψ s lam) (h : GT φ δ) (hδ : δ ≤ 1) (hφ : ∀ t, 0 ≤ φ t)
    (hI : 0 < ∫ t, φ t) : ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T, T₀ ≤ T → ∀ {P : Finset ℕ}, (∀ p ∈ P, p.Prime) → ∀ (z : ℍ) (j : ℕ),
      |(|(s j).im|) - T| ≤ 1 →
      ((∫ t, φ t) / 8) ^ 2 * (∑ p ∈ P, (p : ℝ) / 4) ^ 2 * ‖ψ j z‖ ^ 2 ≤
        ‖ampVec hb (gt_tuned h T).kinv_prf (P ×ˢ {1, 2}) (blCoeff (lam j) P) z‖ ^ 2 := by
  obtain ⟨T₀, hT₀, hlow⟩ := hsel_tuned_lower hb h hδ hφ hI
  refine ⟨T₀, hT₀, fun T hT P hP z j hj => ?_⟩
  have h1 := amplified_BL hb (gt_tuned h T).kinv_prf hP z j
  have h2 := pow_le_pow_left₀ (by positivity) (hlow T hT j hj) 2
  calc ((∫ t, φ t) / 8) ^ 2 * (∑ p ∈ P, (p : ℝ) / 4) ^ 2 * ‖ψ j z‖ ^ 2
      ≤ ‖hsel (kinv (tuned φ T)) (s j)‖ ^ 2 * (∑ p ∈ P, (p : ℝ) / 4) ^ 2 * ‖ψ j z‖ ^ 2 := by gcongr
    _ ≤ _ := h1

end RH.QUE
