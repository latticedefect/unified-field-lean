import Vendor.Whole.Dec24.GravityLaw.Gowdy.Ricci
import Vendor.Whole.Dec30.EinsteinLimit.Riccati
import Mathlib.Analysis.ODE.Gronwall

/-!
# Ripples that become light: an exact example

Item 7 of `dag/plans/2026-12-31_openai_dec31_list.md`. The example is OpenAI's, "Vacuum gravitational collapse III", (1.4) and after; the proof here is our own, in the tree's calculus. No hypothesis.

The plane waves `−2 du dv + A(u)² dx² + B(u)² dy²`, with `A = a e^w`, `B = a e^(−w)`, `w = sin(N u)/N`: the ripple stretches one direction and squeezes the other, `N` times as fast, `1/N` as high.

* **`ricci_rosen`**: the only entry of the Ricci tensor is `R_uu = −(A''/A + B''/B)`.
* **`ripple_isVacuum_iff`**: the wave is a vacuum metric exactly when `a'' + cos²(N u) a = 0`.
* **`ripples_become_light`**: for every `T < π/√2` there are such vacuum waves on `0 < u < T`, one for each large `N`, and they converge uniformly to the metric with `A = B = cos(u/√2)`. That metric is not a vacuum metric: it solves Einstein's equations with a stream of light, `G = du ⊗ du`.
  **The energy of the light is that of the ripples**: on every interval the mean square of the ripples, `∫ 2 w'²`, tends to `∫ 1`, the energy of the stream.

**What it is for.** In join 699 the limit of the quantum circle has light in it, and it is not proved that the light is the energy of the ripples. Here both are computed, in a classical example, and they agree.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ExactRipple

open Set Filter RH.GravityLaw RH.GravityLaw.Calculus
open RH.GravityLaw.Gowdy (HasPD)
open scoped Topology

/-! ## 1. Plane waves -/

/-- `−2 du dv + A(u)² dx² + B(u)² dy²`, in the coordinates `(u, v, x, y)`. -/
def rosen (A B : ℝ → ℝ) : MetricField 4 := fun p => !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, A (p 0) ^ 2, 0; 0, 0, 0, B (p 0) ^ 2]

/-- A function of `u`. -/
theorem hasPD_u {F : ℝ → ℝ} {f : ℝ} {p : Coord 4} (h : HasDerivAt F f (p 0)) : HasPD (fun q => F (q 0)) f 0 p := by
  refine ⟨h.differentiableAt.comp p (differentiableAt_apply (𝕜 := ℝ) (0 : Fin 4) p), fun l => ?_⟩
  rw [coordPartial_coord_fun F l 0 p, h.deriv]
  fin_cases l <;> rfl

theorem inverse_rosen {A B : ℝ → ℝ} {p : Coord 4} (hA : A (p 0) ≠ 0) (hB : B (p 0) ≠ 0) :
    inverseMetric (rosen A B) p = !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, (A (p 0) ^ 2)⁻¹, 0; 0, 0, 0, (B (p 0) ^ 2)⁻¹] := by
  refine inverseMetric_of_mul_eq_one ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rosen, Matrix.mul_apply, Fin.sum_univ_four, hA, hB]

/-- The places of the Christoffel symbols that are not zero: `x, y` are `Γ^v_xx, Γ^v_yy`, and `z, t` are `Γ^x_ux, Γ^y_uy`. -/
def pat (x y z t : ℝ) (l : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ := (![0, !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, x, 0; 0, 0, 0, y],
  !![0, 0, z, 0; 0, 0, 0, 0; z, 0, 0, 0; 0, 0, 0, 0], !![0, 0, 0, t; 0, 0, 0, 0; 0, 0, 0, 0; t, 0, 0, 0]] : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ) l

theorem hasPD_pat {f₁ f₂ f₃ f₄ : Coord 4 → ℝ} {d₁ d₂ d₃ d₄ : ℝ} {p : Coord 4} (h₁ : HasPD f₁ d₁ 0 p) (h₂ : HasPD f₂ d₂ 0 p) (h₃ : HasPD f₃ d₃ 0 p) (h₄ : HasPD f₄ d₄ 0 p) (l i j : Fin 4) :
    HasPD (fun q => pat (f₁ q) (f₂ q) (f₃ q) (f₄ q) l i j) (pat d₁ d₂ d₃ d₄ l i j) 0 p := by
  have z := HasPD.const (p := p) 0
  fin_cases l <;> fin_cases i <;> fin_cases j <;> first | exact z | exact h₁ | exact h₂ | exact h₃ | exact h₄

/-- The metric and its derivative in `u`, in the same way. -/
def met (c x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, c, 0, 0; c, 0, 0, 0; 0, 0, x, 0; 0, 0, 0, y]

theorem hasPD_met {f₁ f₂ : Coord 4 → ℝ} {d₁ d₂ : ℝ} {p : Coord 4} (h₁ : HasPD f₁ d₁ 0 p) (h₂ : HasPD f₂ d₂ 0 p) (i j : Fin 4) : HasPD (fun q => met (-1) (f₁ q) (f₂ q) i j) (met 0 d₁ d₂ i j) 0 p := by
  have z := HasPD.const (p := p) 0
  have m := HasPD.const (p := p) (-1)
  fin_cases i <;> fin_cases j <;> first | exact z | exact m | exact h₁ | exact h₂

section curvature
variable {A A₁ B B₁ : ℝ → ℝ} {p : Coord 4}

theorem christoffel_rosen (hA : HasDerivAt A (A₁ (p 0)) (p 0)) (hB : HasDerivAt B (B₁ (p 0)) (p 0)) (hA0 : A (p 0) ≠ 0) (hB0 : B (p 0) ≠ 0) (l i j : Fin 4) :
    christoffel (rosen A B) l i j p = pat (A (p 0) * A₁ (p 0)) (B (p 0) * B₁ (p 0)) (A₁ (p 0) * (A (p 0))⁻¹) (B₁ (p 0) * (B (p 0))⁻¹) l i j := by
  have d : ∀ k i j, coordPartial k (fun q => rosen A B q i j) p = (![met 0 (2 * A (p 0) * A₁ (p 0)) (2 * B (p 0) * B₁ (p 0)) i j, 0, 0, 0] : Fin 4 → ℝ) k := fun k i j =>
    (hasPD_met ((hasPD_u hA).sq.congr rfl (mul_zero _)) ((hasPD_u hB).sq.congr rfl (mul_zero _)) i j).part k
  simp only [christoffel, d, inverse_rosen hA0 hB0]
  clear d hA hB
  generalize A (p 0) = a at *
  generalize B (p 0) = b at *
  generalize A₁ (p 0) = a₁
  generalize B₁ (p 0) = b₁
  fin_cases l <;> fin_cases i <;> fin_cases j <;> simp [pat, met, Fin.sum_univ_four] <;> field_simp

/-- **The Ricci tensor of a plane wave.** -/
theorem ricci_rosen {a₂ b₂ : ℝ} (hA : ∀ᶠ s in 𝓝 (p 0), HasDerivAt A (A₁ s) s) (hB : ∀ᶠ s in 𝓝 (p 0), HasDerivAt B (B₁ s) s) (hA₁ : HasDerivAt A₁ a₂ (p 0)) (hB₁ : HasDerivAt B₁ b₂ (p 0))
    (hA0 : A (p 0) ≠ 0) (hB0 : B (p 0) ≠ 0) (k j : Fin 4) : ricci (rosen A B) k j p = if k = 0 ∧ j = 0 then -(a₂ / A (p 0) + b₂ / B (p 0)) else 0 := by
  have hc : Tendsto (fun q : Coord 4 => q 0) (𝓝 p) (𝓝 (p 0)) := (continuous_apply (0 : Fin 4)).tendsto p
  have dA := hA.self_of_nhds
  have dB := hB.self_of_nhds
  have hG : ∀ l i j, christoffel (rosen A B) l i j =ᶠ[𝓝 p] fun q => pat (A (q 0) * A₁ (q 0)) (B (q 0) * B₁ (q 0)) (A₁ (q 0) * (A (q 0))⁻¹) (B₁ (q 0) * (B (q 0))⁻¹) l i j := fun l i j => by
    filter_upwards [hc.eventually hA, hc.eventually hB, hc.eventually (dA.continuousAt.eventually_ne hA0), hc.eventually (dB.continuousAt.eventually_ne hB0)] with q h1 h2 h3 h4
    exact christoffel_rosen h1 h2 h3 h4 l i j
  have hP := hasPD_pat (p := p) (hasPD_u (dA.fun_mul hA₁)) (hasPD_u (dB.fun_mul hB₁)) (hasPD_u (hA₁.fun_mul (dA.fun_inv hA0))) (hasPD_u (hB₁.fun_mul (dB.fun_inv hB0)))
  rw [ricci_of_eventuallyEq (G := fun l i j q => pat (A (q 0) * A₁ (q 0)) (B (q 0) * B₁ (q 0)) (A₁ (q 0) * (A (q 0))⁻¹) (B₁ (q 0) * (B (q 0))⁻¹) l i j) hG]
  simp only [(hP _ _ _).part]
  clear hP hG hc dA dB hA hB hA₁ hB₁
  generalize A (p 0) = a at *
  generalize B (p 0) = b at *
  generalize A₁ (p 0) = a₁
  generalize B₁ (p 0) = b₁
  fin_cases k <;> fin_cases j <;> simp [pat, Fin.sum_univ_four] <;> field_simp <;> ring
end curvature

/-- Away from the two sides all these metrics agree. -/
theorem rosen_off {A B A' B' : ℝ → ℝ} (p : Coord 4) {i j : Fin 4} (h2 : ¬(i = 2 ∧ j = 2)) (h3 : ¬(i = 3 ∧ j = 3)) : rosen A B p i j = rosen A' B' p i j := by
  have key : ∀ c x y x' y' : ℝ, met c x y i j = met c x' y' i j := fun c x y x' y' => by
    fin_cases i <;> fin_cases j <;> simp [met] at h2 h3 ⊢
  have e : ∀ A B : ℝ → ℝ, rosen A B p = met (-1) (A (p 0) ^ 2) (B (p 0) ^ 2) := fun _ _ => by unfold rosen met; rfl
  rw [e, e]; exact key _ _ _ _ _

/-- **A plane wave with a stream of light along it**: the source `ρ du ⊗ du`. Its trace is zero, `u` being null. -/
def stream (ρ : ℝ) : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ := fun _ k j => if k = 0 ∧ j = 0 then ρ else 0

theorem einstein_stream {A B : ℝ → ℝ} {p : Coord 4} (hA0 : A (p 0) ≠ 0) (hB0 : B (p 0) ≠ 0) {ρ : ℝ} (h : ∀ k j, ricci (rosen A B) k j p = if k = 0 ∧ j = 0 then ρ else 0) (k j : Fin 4) :
    einsteinTensor (rosen A B) k j p + 0 * rosen A B p k j = 1 * stream ρ p k j := by
  have hR : scalarCurvature (rosen A B) p = 0 := by
    simp only [scalarCurvature, h, inverse_rosen hA0 hB0]
    simp [Fin.sum_univ_four]
  rw [einsteinTensor, hR, h, stream]; ring

/-! ## 2. The ripple -/

/-- The height of the ripple. -/
def w (N u : ℝ) : ℝ := Real.sin (N * u) / N

theorem w_deriv {N : ℝ} (hN : N ≠ 0) (u : ℝ) : HasDerivAt (w N) (Real.cos (N * u)) u := by
  have h := ((Real.hasDerivAt_sin (N * u)).comp u ((hasDerivAt_id u).const_mul N)).div_const N
  refine h.congr_deriv ?_
  field_simp

/-- The two directions of the wave with the amplitude `a`, `s = ±1`. -/
def side (N s : ℝ) (a : ℝ → ℝ) (u : ℝ) : ℝ := a u * Real.exp (s * w N u)
def side₁ (N s : ℝ) (a a₁ : ℝ → ℝ) (u : ℝ) : ℝ := (a₁ u + a u * (s * Real.cos (N * u))) * Real.exp (s * w N u)

theorem side_deriv {N : ℝ} (hN : N ≠ 0) (s : ℝ) {a a₁ : ℝ → ℝ} {u : ℝ} (h : HasDerivAt a (a₁ u) u) : HasDerivAt (side N s a) (side₁ N s a a₁ u) u := by
  refine (h.fun_mul (((w_deriv hN u).const_mul s).exp)).congr_deriv ?_
  rw [side₁]; ring

theorem side₁_deriv {N : ℝ} (hN : N ≠ 0) (s : ℝ) {a a₁ : ℝ → ℝ} {a₂ u : ℝ} (h : HasDerivAt a (a₁ u) u) (h₁ : HasDerivAt a₁ a₂ u) :
    HasDerivAt (side₁ N s a a₁) ((a₂ + 2 * a₁ u * (s * Real.cos (N * u)) + a u * (s * (-(N * Real.sin (N * u)))) + a u * (s * Real.cos (N * u)) ^ 2) * Real.exp (s * w N u)) u := by
  have hc : HasDerivAt (fun u => s * Real.cos (N * u)) (s * (-(N * Real.sin (N * u)))) u := by
    refine (((Real.hasDerivAt_cos (N * u)).comp u ((hasDerivAt_id u).const_mul N)).const_mul s).congr_deriv ?_
    ring
  refine ((h₁.fun_add (h.fun_mul hc)).fun_mul (((w_deriv hN u).const_mul s).exp)).congr_deriv ?_
  ring

/-- The wave. -/
def ripple (N : ℝ) (a : ℝ → ℝ) : MetricField 4 := rosen (side N 1 a) (side N (-1) a)

/-- **The curvature of the ripple**: the focusing of the amplitude against the square of the ripple's slope. -/
theorem ricci_ripple {N : ℝ} (hN : N ≠ 0) {a a₁ : ℝ → ℝ} {a₂ : ℝ} {p : Coord 4} (h : ∀ᶠ s in 𝓝 (p 0), HasDerivAt a (a₁ s) s) (h₁ : HasDerivAt a₁ a₂ (p 0)) (h0 : a (p 0) ≠ 0) (k j : Fin 4) :
    ricci (ripple N a) k j p = if k = 0 ∧ j = 0 then -2 * (a₂ / a (p 0) + Real.cos (N * p 0) ^ 2) else 0 := by
  have e := fun s : ℝ => Real.exp_ne_zero (s * w N (p 0))
  rw [ripple, ricci_rosen (h.mono fun s hs => side_deriv hN 1 hs) (h.mono fun s hs => side_deriv hN (-1) hs) (side₁_deriv hN 1 h.self_of_nhds h₁) (side₁_deriv hN (-1) h.self_of_nhds h₁) (mul_ne_zero h0 (e 1)) (mul_ne_zero h0 (e (-1)))]
  congr 1
  have q := fun X s : ℝ => mul_div_mul_right X (a (p 0)) (e s)
  rw [side, side, q, q]
  field_simp; ring

/-- **The ripple is a vacuum metric exactly when its amplitude bends by `a'' + cos²(N u) a = 0`.** -/
theorem ripple_isVacuum_iff {N : ℝ} (hN : N ≠ 0) {a a₁ a₂ : ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I) (h : ∀ u ∈ I, HasDerivAt a (a₁ u) u) (h₁ : ∀ u ∈ I, HasDerivAt a₁ (a₂ u) u) (h0 : ∀ u ∈ I, a u ≠ 0) :
    IsVacuum (ripple N a) {p | p 0 ∈ I} ↔ ∀ u ∈ I, a₂ u + Real.cos (N * u) ^ 2 * a u = 0 := by
  have key : ∀ p : Coord 4, p 0 ∈ I → ∀ k j, ricci (ripple N a) k j p = if k = 0 ∧ j = 0 then -2 * (a₂ (p 0) / a (p 0) + Real.cos (N * p 0) ^ 2) else 0 := fun p hp =>
    ricci_ripple hN (eventually_of_mem (hI.mem_nhds hp) h) (h₁ _ hp) (h0 _ hp)
  have alg : ∀ u ∈ I, (-2 * (a₂ u / a u + Real.cos (N * u) ^ 2) = 0 ↔ a₂ u + Real.cos (N * u) ^ 2 * a u = 0) := fun u hu => by
    have := h0 u hu
    constructor <;> intro hh
    · field_simp at hh; linarith
    · rw [show a₂ u = -(Real.cos (N * u) ^ 2 * a u) by linarith]; field_simp; ring
  constructor
  · intro hv u hu
    have := hv ![u, 0, 0, 0] hu 0 0
    rw [key _ hu, if_pos ⟨rfl, rfl⟩] at this
    exact (alg u hu).1 this
  · intro hh p hp k j
    rw [key p hp]
    split_ifs
    · exact (alg _ hp).2 (hh _ hp)
    · rfl

/-! ## 3. The amplitude -/

/-- The amplitude of the limit, and its slope. -/
def lim (u : ℝ) : ℝ := Real.cos (u / √2)
def lim₁ (u : ℝ) : ℝ := -(Real.sin (u / √2) / √2)

theorem lim_deriv (u : ℝ) : HasDerivAt lim (lim₁ u) u ∧ HasDerivAt lim₁ (-(1 / 2 * lim u)) u := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : √2 ≠ 0 := by positivity
  have hd : HasDerivAt (fun u : ℝ => u / √2) (1 / √2) u := (hasDerivAt_id u).div_const _
  constructor
  · refine ((Real.hasDerivAt_cos (u / √2)).comp u hd).congr_deriv ?_
    rw [lim₁]; ring
  · refine ((((Real.hasDerivAt_sin (u / √2)).comp u hd).div_const √2).fun_neg).congr_deriv ?_
    rw [lim]; field_simp; rw [h2]; ring

/-- **The amplitude exists, and is near `cos(u/√2)` with an error `C/N`.** -/
theorem exists_amplitude {T : ℝ} (hT : 0 < T) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∃ a a₁ : ℝ → ℝ, a 0 = 1 ∧ a₁ 0 = 0 ∧
    (∀ u ∈ Ioo 0 T, HasDerivAt a (a₁ u) u ∧ HasDerivAt a₁ (-(Real.cos (N * u) ^ 2 * a u)) u) ∧ ∀ u ∈ Icc 0 T, |a u - lim u| ≤ C / N ∧ |a₁ u - lim₁ u| ≤ C / N := by
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp T := ⟨_, rfl⟩
  have hE1 : 1 ≤ E := hE ▸ Real.one_le_exp hT.le
  refine ⟨E ^ 2 + E, by positivity, fun N hN => ?_⟩
  have hN0 : 0 < N := by linarith
  -- the equation as a system
  obtain ⟨M, hM⟩ : ∃ M : ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ), M = fun u => (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((-(Real.cos (N * u) ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) := ⟨_, rfl⟩
  have hMv : ∀ u (x : ℝ × ℝ), M u x = (x.2, -(Real.cos (N * u) ^ 2) * x.1) := fun u x => by rw [hM]; rfl
  have hMc : Continuous M := by
    have h1 : Continuous fun u : ℝ => (-(Real.cos (N * u) ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ := by fun_prop
    have h2 : M = fun u => (ContinuousLinearMap.inl ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ) + (ContinuousLinearMap.inr ℝ ℝ ℝ).comp ((-(Real.cos (N * u) ^ 2)) • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
      funext u; ext x <;> simp [hM]
    rw [h2]
    exact continuous_const.add (continuous_const.clm_comp h1)
  obtain ⟨z, z0, hz⟩ := RH.GravityLaw.EinsteinLimit.exists_linear_flow hT.le hMc.continuousOn ((1 : ℝ), (0 : ℝ))
  have cz : ContinuousOn z (Icc 0 T) := fun u hu => (hz u hu).continuousWithinAt
  have right : ∀ {f : ℝ → ℝ × ℝ} {f' : ℝ × ℝ} {u : ℝ}, u ∈ Ico 0 T → HasDerivWithinAt f f' (Icc 0 T) u → HasDerivWithinAt f f' (Ici u) u := fun hu h => h.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
  have cos1 : ∀ x : ℝ, |Real.cos x ^ 2| ≤ 1 := fun x => by rw [abs_of_nonneg (sq_nonneg _)]; exact Real.cos_sq_le_one x
  -- it is bounded
  have hb : ∀ u ∈ Icc 0 T, ‖z u‖ ≤ E := fun u hu => by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := z) (f' := fun u => M u (z u)) (δ := 1) (K := 1) (ε := 0) cz (fun u hu => right hu (hz u (Ico_subset_Icc_self hu))) (by rw [z0]; simp [Prod.norm_def]) (fun u _ => by
      rw [hMv, one_mul, add_zero, Prod.norm_def, Prod.norm_def]
      refine max_le (le_max_right _ _) ((le_of_eq (norm_mul _ _)).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (le_max_left _ _)))
      rw [norm_neg, Real.norm_eq_abs]; exact cos1 _) u hu
    rw [gronwallBound_ε0, one_mul, one_mul, sub_zero] at h
    exact h.trans (hE ▸ Real.exp_le_exp.2 hu.2)
  have b1 : ∀ u ∈ Icc 0 T, |(z u).1| ≤ E := fun u hu => (norm_fst_le (z u)).trans (hb u hu)
  have b2 : ∀ u ∈ Icc 0 T, |(z u).2| ≤ E := fun u hu => (norm_snd_le (z u)).trans (hb u hu)
  have d1 : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun u => (z u).1) (z u).2 (Icc 0 T) u := fun u hu => by
    have := (hz u hu).fst; rw [hMv] at this; exact this
  have d2 : ∀ u ∈ Icc 0 T, HasDerivWithinAt (fun u => (z u).2) (-(Real.cos (N * u) ^ 2) * (z u).1) (Icc 0 T) u := fun u hu => by
    have := (hz u hu).snd; rw [hMv] at this; exact this
  -- the difference from the limit, with the fast part of the slope moved to the left
  obtain ⟨y, hy⟩ : ∃ y : ℝ → ℝ × ℝ, y = fun u => ((z u).1 - lim u, (z u).2 - lim₁ u + Real.sin (2 * N * u) * (z u).1 / (4 * N)) := ⟨_, rfl⟩
  have dy : ∀ u ∈ Icc 0 T, HasDerivWithinAt y ((z u).2 - lim₁ u, -(1 / 2 * ((z u).1 - lim u)) + Real.sin (2 * N * u) * (z u).2 / (4 * N)) (Icc 0 T) u := fun u hu => by
    have hs : HasDerivAt (fun u : ℝ => Real.sin (2 * N * u)) (Real.cos (2 * N * u) * (2 * N)) u := by
      refine ((Real.hasDerivAt_sin (2 * N * u)).comp u ((hasDerivAt_id u).const_mul (2 * N))).congr_deriv ?_
      ring
    have h1 := (d1 u hu).fun_sub (lim_deriv u).1.hasDerivWithinAt
    have h2 := ((d2 u hu).fun_sub (lim_deriv u).2.hasDerivWithinAt).fun_add ((hs.hasDerivWithinAt.fun_mul (d1 u hu)).div_const (4 * N))
    rw [hy]
    refine h1.prodMk (h2.congr_deriv ?_)
    have hcos : Real.cos (2 * N * u) = 2 * Real.cos (N * u) ^ 2 - 1 := by rw [mul_assoc, Real.cos_two_mul]
    rw [hcos]; field_simp; ring
  have hsm : ∀ u : ℝ, ∀ x : ℝ, |x| ≤ E → |Real.sin (2 * N * u) * x / (4 * N)| ≤ E / (4 * N) := fun u x hx => by
    rw [abs_div, abs_mul, abs_of_pos (show 0 < 4 * N by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (mul_le_mul (Real.abs_sin_le_one _) hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hyb : ∀ u ∈ Icc 0 T, ‖y u‖ ≤ E ^ 2 / (4 * N) := fun u hu => by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le (f := y) (δ := 0) (K := 1) (ε := E / (4 * N)) (fun u hu => (dy u hu).continuousWithinAt) (fun u hu => right hu (dy u (Ico_subset_Icc_self hu)))
      (by rw [hy]; simp [z0, lim, lim₁]) (fun u hu => by
        have hu := Ico_subset_Icc_self hu
        have n1 : |(z u).1 - lim u| ≤ ‖y u‖ := by have := norm_fst_le (y u); rw [hy] at this ⊢; exact this
        have n2 : |(z u).2 - lim₁ u + Real.sin (2 * N * u) * (z u).1 / (4 * N)| ≤ ‖y u‖ := by have := norm_snd_le (y u); rw [hy] at this ⊢; exact this
        have s1 := hsm u _ (b1 u hu)
        have s2 := hsm u _ (b2 u hu)
        rw [one_mul, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        rw [abs_le] at n1 n2 s1 s2
        refine max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith [n1.1, n1.2, norm_nonneg (y u)], by linarith [n1.1, n1.2, norm_nonneg (y u)]⟩)) u hu
    rw [gronwallBound_of_K_ne_0 one_ne_zero] at h
    simp only [zero_mul, zero_add, one_mul, div_one, sub_zero] at h
    refine h.trans ?_
    have h2 : Real.exp u ≤ E := hE ▸ Real.exp_le_exp.2 hu.2
    calc E / (4 * N) * (Real.exp u - 1) ≤ E / (4 * N) * E := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  refine ⟨fun u => (z u).1, fun u => (z u).2, congrArg Prod.fst z0, congrArg Prod.snd z0, fun u hu => ?_, fun u hu => ?_⟩
  · have hn : Icc 0 T ∈ 𝓝 u := Icc_mem_nhds hu.1 hu.2
    exact ⟨(d1 u (Ioo_subset_Icc_self hu)).hasDerivAt hn, ((d2 u (Ioo_subset_Icc_self hu)).hasDerivAt hn).congr_deriv (by ring)⟩
  · have n1 : |(z u).1 - lim u| ≤ ‖y u‖ := by have := norm_fst_le (y u); rw [hy] at this ⊢; exact this
    have n2 : |(z u).2 - lim₁ u + Real.sin (2 * N * u) * (z u).1 / (4 * N)| ≤ ‖y u‖ := by have := norm_snd_le (y u); rw [hy] at this ⊢; exact this
    have s1 := hsm u _ (b1 u hu)
    have h3 := hyb u hu
    have e1 : E ^ 2 / (4 * N) + E / (4 * N) ≤ (E ^ 2 + E) / N := by
      rw [← add_div]; exact div_le_div_of_nonneg_left (by positivity) hN0 (by linarith)
    have e2 : 0 ≤ E / (4 * N) := by positivity
    refine ⟨by linarith, ?_⟩
    rw [abs_le] at n2 s1 ⊢
    constructor <;> linarith

/-! ## 4. Ripples become light -/

theorem lim_pos {T u : ℝ} (hT : T < Real.pi / √2) (hu : u ∈ Icc 0 T) : lim T ≤ lim u ∧ 0 < lim T := by
  have h0 : 0 < √2 := by positivity
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : T / √2 < Real.pi / 2 := by
    rw [lt_div_iff₀ h0] at hT
    have h6 := mul_lt_mul_of_pos_right hT h0
    have h7 : T * √2 * √2 = T * 2 := by rw [mul_assoc, ← sq, h2]
    rw [div_lt_div_iff₀ h0 two_pos]; linarith
  have h4 : 0 ≤ T := hu.1.trans hu.2
  constructor
  · exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg hu.1 h0.le) (by linarith [Real.pi_pos]) (div_le_div_of_nonneg_right hu.2 h0.le)
  · have h5 : 0 ≤ T / √2 := by positivity
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h3⟩

/-- **The mean square of the ripples on an interval**: `∫ 2 w'²` is its length, up to `1/N`. -/
theorem ripple_energy (s t : ℝ) : Tendsto (fun N : ℕ => ∫ u in s..t, 2 * Real.cos (N * u) ^ 2) atTop (𝓝 (∫ _u in s..t, (1 : ℝ))) := by
  have h1 : ∀ᶠ N : ℕ in atTop, ∫ u in s..t, 2 * Real.cos (N * u) ^ 2 = (t - s) + (Real.sin (2 * N * t) - Real.sin (2 * N * s)) / 2 * (1 / (N : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ => u + Real.sin (2 * N * u) / (2 * N)) (2 * Real.cos (N * u) ^ 2) u := fun u => by
      refine ((hasDerivAt_id u).fun_add ((((Real.hasDerivAt_sin (2 * N * u)).comp u ((hasDerivAt_id u).const_mul (2 * (N : ℝ))))).div_const (2 * N))).congr_deriv ?_
      have hcos : Real.cos (2 * N * u) = 2 * Real.cos (N * u) ^ 2 - 1 := by rw [mul_assoc, Real.cos_two_mul]
      rw [hcos]; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    field_simp; ring
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have h2 : Tendsto (fun N : ℕ => (Real.sin (2 * N * t) - Real.sin (2 * N * s)) / 2 * (1 / (N : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ 1 / (N : ℝ) by positivity)]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [Real.norm_eq_abs, abs_le]
    have a := abs_le.1 (Real.abs_sin_le_one (2 * N * t))
    have b := abs_le.1 (Real.abs_sin_le_one (2 * N * s))
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have h3 := (h2.const_add (t - s)).congr' (h1.mono fun N h => h.symm)
  simpa using h3

/-- One side of the wave is near the limit. -/
theorem side_near {C N a c s : ℝ} (hN : 2 ≤ N) (hC : 0 < C) (hc : |c| ≤ 1) (hs : |s| = 1) (ha : |a - c| ≤ C / N) (u : ℝ) : |(a * Real.exp (s * w N u)) ^ 2 - c ^ 2| ≤ ((C + 1) ^ 2 * 4 + C * (C + 2)) / N := by
  have hN0 : 0 < N := by linarith
  have hw : |2 * (s * w N u)| ≤ 2 / N := by
    rw [abs_mul, abs_mul, hs, one_mul, abs_two, w, abs_div, abs_of_pos hN0, mul_div_assoc']
    exact div_le_div_of_nonneg_right (by linarith [Real.abs_sin_le_one (N * u)]) hN0.le
  have h1 : 2 / N ≤ 1 := by rw [div_le_one hN0]; exact hN
  have he := Real.abs_exp_sub_one_le (hw.trans h1)
  have hCN : C / N ≤ C := div_le_self hC.le (by linarith)
  have ha1 : |a| ≤ C + 1 := by
    have := abs_sub_abs_le_abs_sub a c; linarith
  have e1 : (a * Real.exp (s * w N u)) ^ 2 - c ^ 2 = a ^ 2 * (Real.exp (2 * (s * w N u)) - 1) + (a - c) * (a + c) := by
    rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring
  rw [e1]
  have p1 : |a ^ 2 * (Real.exp (2 * (s * w N u)) - 1)| ≤ (C + 1) ^ 2 * (4 / N) := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha1 2) (he.trans (by rw [show 4 / N = 2 * (2 / N) by ring]; linarith)) (abs_nonneg _) (by positivity)
  have p2 : |(a - c) * (a + c)| ≤ C / N * (C + 2) := by
    rw [abs_mul]
    exact mul_le_mul ha ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
  refine (abs_add_le _ _).trans ((add_le_add p1 p2).trans (le_of_eq ?_))
  ring

/-- **Ripples become light.** For every `T < π/√2` there are amplitudes `a N` such that, for all large `N`, the wave `ripple N (a N)` on `0 < u < T` is a vacuum metric, and as `N → ∞` every entry of it converges, uniformly on `0 ≤ u ≤ T`, to the metric with both sides `cos(u/√2)`.
The limit solves Einstein's equations not in the vacuum but with the stream of light `du ⊗ du`; and on every interval the mean square of the ripples tends to the energy of the stream. No hypothesis. -/
theorem ripples_become_light {T : ℝ} (hT : 0 < T) (hT' : T < Real.pi / √2) : ∃ a : ℕ → ℝ → ℝ,
    (∀ᶠ N : ℕ in atTop, IsVacuum (ripple N (a N)) {p | p 0 ∈ Ioo 0 T}) ∧
    (∀ i j, TendstoUniformlyOn (fun (N : ℕ) (p : Coord 4) => ripple N (a N) p i j) (fun p => rosen lim lim p i j) atTop {p | p 0 ∈ Icc 0 T}) ∧
    EinsteinEquation (rosen lim lim) 0 1 (stream 1) {p | p 0 ∈ Ioo 0 T} ∧
    ∀ s t : ℝ, Tendsto (fun N : ℕ => ∫ u in s..t, 2 * deriv (w N) u ^ 2) atTop (𝓝 (∫ u in s..t, stream 1 ![u, 0, 0, 0] 0 0)) := by
  obtain ⟨C, hC, H⟩ := exists_amplitude hT
  have H' : ∀ N : ℕ, ∃ a a₁ : ℝ → ℝ, 1 ≤ N → (∀ u ∈ Ioo 0 T, HasDerivAt a (a₁ u) u ∧ HasDerivAt a₁ (-(Real.cos (N * u) ^ 2 * a u)) u) ∧ ∀ u ∈ Icc 0 T, |a u - lim u| ≤ C / N := fun N => by
    by_cases h : 1 ≤ N
    · obtain ⟨a, a₁, -, -, h1, h2⟩ := H N (by exact_mod_cast h)
      exact ⟨a, a₁, fun _ => ⟨h1, fun u hu => (h2 u hu).1⟩⟩
    · exact ⟨0, 0, fun h' => absurd h' h⟩
  choose a a₁ ha using H'
  have small : ∀ {D e : ℝ}, 0 < e → ∀ᶠ N : ℕ in atTop, D / (N : ℝ) < e := fun he => (tendsto_const_div_atTop_nhds_zero_nat _).eventually (gt_mem_nhds he)
  refine ⟨a, ?_, fun i j => ?_, ?_, fun s t => ?_⟩
  · have hl := (lim_pos hT' (left_mem_Icc.2 hT.le)).2
    filter_upwards [eventually_ge_atTop 1, small hl] with N hN h1
    have hN0 : (N : ℝ) ≠ 0 := by have : (0 : ℝ) < N := by exact_mod_cast hN
                                 exact this.ne'
    refine (ripple_isVacuum_iff hN0 isOpen_Ioo (fun u hu => ((ha N hN).1 u hu).1) (fun u hu => ((ha N hN).1 u hu).2) fun u hu => ?_).2 fun u _ => by ring
    have h2 := (abs_le.1 ((ha N hN).2 u (Ioo_subset_Icc_self hu))).1
    have h3 := (lim_pos hT' (Ioo_subset_Icc_self hu)).1
    exact (by linarith : 0 < a N u).ne'
  · refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
    filter_upwards [eventually_ge_atTop 2, small (D := (C + 1) ^ 2 * 4 + C * (C + 2)) he] with N hN h1 p hp
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 := (ha N (by omega)).2 (p 0) hp
    have k1 := side_near hN2 hC (Real.abs_cos_le_one _) (abs_one) h2 (p 0)
    have k2 := side_near hN2 hC (Real.abs_cos_le_one _) (by rw [abs_neg, abs_one]) h2 (p 0) (s := -1)
    rw [dist_comm, Real.dist_eq]
    by_cases c2 : i = 2 ∧ j = 2
    · obtain ⟨rfl, rfl⟩ := c2
      exact k1.trans_lt h1
    by_cases c3 : i = 3 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := c3
      exact k2.trans_lt h1
    rw [ripple, rosen_off (A' := lim) (B' := lim) p c2 c3, sub_self, abs_zero]; exact he
  · intro p hp k j
    have hne : lim (p 0) ≠ 0 := by
      have := lim_pos hT' (Ioo_subset_Icc_self hp); exact (this.2.trans_le this.1).ne'
    refine einstein_stream hne hne (fun k j => ?_) k j
    rw [ricci_rosen (.of_forall fun s => (lim_deriv s).1) (.of_forall fun s => (lim_deriv s).1) (lim_deriv _).2 (lim_deriv _).2 hne hne]
    congr 1
    field_simp; ring
  · refine ((ripple_energy s t).congr' ?_).trans_eq ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN0 : (N : ℝ) ≠ 0 := by have : (0 : ℝ) < N := by exact_mod_cast hN
                                   exact this.ne'
      exact intervalIntegral.integral_congr fun u _ => by simp only [(w_deriv hN0 u).deriv]
    · simp [stream]

end RH.ExactRipple

#print axioms RH.ExactRipple.ricci_rosen
#print axioms RH.ExactRipple.ripple_isVacuum_iff
#print axioms RH.ExactRipple.exists_amplitude
#print axioms RH.ExactRipple.ripples_become_light
