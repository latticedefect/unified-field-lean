import Vendor.Whole.Dec25.WeakCoupling.TwoTurns

/-!
# One principle for two theories: the action is the square of what does not close

Tom, 2026-12-26: "lets use his path to derive our from first priniples ans see where are our lean is". His path is Turok's, for the four-derivative scalar (arXiv:2607.00096, 2608.12210): one symmetry fixes
the action to one square with one coupling, the square makes the field act on itself, the coupling grows with the distance, and a gap is expected.

| step | his theory | Wilson's SU(2) lattice | in Lean |
|---|---|---|---|
| 1. blind to the frame | shift of `σ`, a factor on `Ω = e^{λσ}` | a turn of the frame at a site | **`frame_blind`**: a price blind to the frame is a function of `½tr P` alone |
| 2. a square, one coupling in front | `(□σ + λ(∂σ)²)² = (□Ω/(λΩ))²`, `host_curvature` | `β/2 · ∑ (distance of P from 1)²` | **`action_is_square`**, `no_action_iff` |
| 3. it acts on itself | cubic and quartic terms from the one `λ` | only through what does not commute | **`self_force`**, `no_self_force_iff`, `TwoTurns.two_turns_third` |
| 4. averaging keeps the form | an identity of the symmetry, checked to three loops | Gauss's law and the split of the cost, exact; one coupling at every level | `no_net_flux`, `ScaleSplit.cost_split`; the levels in OpenAI's construction, above the coupling 650000 |
| 5. the coupling grows with distance | `−5λ³`, to six loops through the map to a quartic field | `11/(6π²) · ricci · log` for each block | ym_gap `RicciFlow.transfer_ricci`, above the coupling 650000 |
| 6. strong at long distance | expected | from 650000 down to `1/8` | **open** |
| 7. the gap | expected, first lattice runs | at `β ≤ 1/8`, every size of lattice | `SpectralWeight.smallBox_two_eighth`, `OneBox.uniformGap_of_smallBox` |

**Triviality check.** Steps 1 to 3 are algebra on the unit quaternions and a derivative of an exponential. Nothing in this file is about the state, and none of it is progress on step 6. What it shows is
where the two theories part: his continuous turns form one line and commute, so what `self_force` measures has no counterpart there, and his coupling grows from the sign of the square's image, a quartic
field at negative coupling.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SharedLink

open StatementsV3 YMCentre.Toy2D Finset
open YMCentre.Compactified (cartan)

/-! ### His field -/

/-- The second derivative of `Ω = e^{λσ}` along one direction. -/
lemma host_second {lam s' s'' : ℝ} {σ dσ : ℝ → ℝ} (h1 : ∀ t, HasDerivAt σ (dσ t) t) (h2 : HasDerivAt dσ s'' 0) (h0 : dσ 0 = s') :
    HasDerivAt (fun t => lam * dσ t * Real.exp (lam * σ t)) (lam * Real.exp (lam * σ 0) * (s'' + lam * s' ^ 2)) 0 := by
  have h := ((h2.const_mul lam).fun_mul ((h1 0).const_mul lam).exp)
  refine h.congr_deriv ?_
  rw [h0]; ring

/-- **Turok's square is a curvature**: with `Ω = e^{λσ}`, and any signs `ε` of the directions, the sum of the second derivatives of `Ω` is `λ Ω (□σ + λ (∂σ)²)`. So `□σ + λ(∂σ)²`, whose square is
his action, is `□Ω/(λΩ)`: what is left of the curvature of the metric `Ω² η`, with the one coupling in front. -/
theorem host_curvature {ι : Type*} [Fintype ι] (ε s' s'' : ι → ℝ) {lam : ℝ} (hl : lam ≠ 0) (σ₀ : ℝ) :
    ((∑ i, ε i * (lam * Real.exp (lam * σ₀) * (s'' i + lam * s' i ^ 2))) / (lam * Real.exp (lam * σ₀))) ^ 2 =
      (∑ i, ε i * s'' i + lam * ∑ i, ε i * s' i ^ 2) ^ 2 := by
  have h : lam * Real.exp (lam * σ₀) ≠ 0 := mul_ne_zero hl (Real.exp_pos _).ne'
  congr 1
  rw [div_eq_iff h, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Ours: only the trace is seen -/

lemma cartan_coords (θ : ℝ) : c0 (cartan θ) = Real.cos θ ∧ c1 (cartan θ) = Real.sin θ ∧ c2 (cartan θ) = 0 ∧ c3 (cartan θ) = 0 := by
  have h00 : ((cartan θ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := cartan_zero_zero θ
  have h10 : ((cartan θ : SUN 2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := cartan_one_zero θ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [c0, h00]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
  · rw [c1, h00]; simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re]
  · rw [c2, h10]; rfl
  · rw [c3, h10]; rfl

lemma cartan_flip (θ : ℝ) : cartan (-θ) = unit 1 * cartan θ * (unit 1)⁻¹ := by
  obtain ⟨a0, a1, a2, a3⟩ := cartan_coords θ
  obtain ⟨b0, b1, b2, b3⟩ := cartan_coords (-θ)
  have u : unit 1 = su2 0 0 1 0 (by norm_num) := rfl
  refine sun2_ext ?_ ?_ ?_ ?_ <;> simp only [b0, b1, b2, b3, u, c0_mul, c1_mul, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv, c0_su2, c1_su2, c2_su2, c3_su2, a0, a1, a2, a3, Real.cos_neg, Real.sin_neg] <;> ring

/-- Two elements with the same half trace differ by a frame. -/
theorem same_trace_conj {P Q : SUN 2} (h : c0 P = c0 Q) : ∃ g : SUN 2, Q = g * P * g⁻¹ := by
  obtain ⟨A, θ, rfl⟩ := exists_conj_cartan P
  obtain ⟨B, φ, rfl⟩ := exists_conj_cartan Q
  rw [c0_conj, c0_conj, (cartan_coords θ).1, (cartan_coords φ).1, Real.cos_eq_cos_iff] at h
  have same : ∀ {x y : ℝ}, Real.cos x = Real.cos y → Real.sin x = Real.sin y → cartan x = cartan y := fun {x y} hc hs => by
    obtain ⟨a0, a1, a2, a3⟩ := cartan_coords x
    obtain ⟨b0, b1, b2, b3⟩ := cartan_coords y
    exact sun2_ext (by rw [a0, b0, hc]) (by rw [a1, b1, hs]) (by rw [a2, b2]) (by rw [a3, b3])
  obtain ⟨k, hk | hk⟩ := h
  · refine ⟨B * A⁻¹, ?_⟩
    have e : cartan φ = cartan θ := same (by rw [hk, add_comm, mul_comm (2 : ℝ), mul_assoc, Real.cos_add_int_mul_two_pi]) (by rw [hk, add_comm, mul_comm (2 : ℝ), mul_assoc, Real.sin_add_int_mul_two_pi])
    rw [e]; group
  · refine ⟨B * unit 1 * A⁻¹, ?_⟩
    have e : cartan φ = cartan (-θ) := same (by rw [hk, sub_eq_neg_add, mul_comm (2 : ℝ), mul_assoc, Real.cos_add_int_mul_two_pi]) (by rw [hk, sub_eq_neg_add, mul_comm (2 : ℝ), mul_assoc, Real.sin_add_int_mul_two_pi])
    rw [e, cartan_flip]; group

/-- **Blind to the frame, a plaquette's price is a function of `½tr` alone.** -/
theorem frame_blind {α : Type*} (f : SUN 2 → α) (hf : ∀ g P, f (g * P * g⁻¹) = f P) {P Q : SUN 2} (h : c0 P = c0 Q) : f P = f Q := by
  obtain ⟨g, rfl⟩ := same_trace_conj h
  exact (hf g P).symm

/-! ### Ours: the square -/

/-- How far a loop is from closing, squared: the distance from `P` to `1` on the sphere of unit quaternions. -/
def gapSq (P : SUN 2) : ℝ := (c0 P - 1) ^ 2 + c1 P ^ 2 + c2 P ^ 2 + c3 P ^ 2

lemma gapSq_eq (P : SUN 2) : gapSq P = 2 * (1 - c0 P) := by
  have := sum_sq P
  unfold gapSq; linarith

lemma gapSq_nonneg (P : SUN 2) : 0 ≤ gapSq P := by unfold gapSq; positivity

lemma gapSq_eq_zero {P : SUN 2} : gapSq P = 0 ↔ P = 1 := by
  obtain ⟨o0, o1, o2, o3⟩ := c_one
  constructor
  · intro h
    have h0 := sum_sq P
    rw [gapSq_eq] at h
    have e0 : c0 P = 1 := by linarith
    rw [e0] at h0
    refine sun2_ext (by rw [e0, o0]) ?_ ?_ ?_ <;> [rw [o1]; rw [o2]; rw [o3]] <;> nlinarith [sq_nonneg (c1 P), sq_nonneg (c2 P), sq_nonneg (c3 P)]
  · rintro rfl; rw [gapSq_eq, o0]; ring

section Lattice

variable {L : ℕ} [NeZero L] {β : ℝ}

/-- **Wilson's action is a square**: half the coupling times the sum over the plaquettes of how far each is from closing, squared. The coupling stands in front and nowhere else. -/
theorem action_is_square (β : ℝ) (U : LatticeConfig 2 L) :
    wilsonAction 2 L β U = β / 2 * ∑ x : LatticeSite L, ∑ μ : Fin 4, ∑ ν ∈ univ.filter (fun ν : Fin 4 => μ < ν), gapSq (plaquetteHolonomy U x μ ν) := by
  unfold wilsonAction localWilsonDensity
  rw [div_mul_eq_mul_div, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [gapSq_eq, ← halfReTr_eq]
  simp only [YMCentre.Compactified.halfReTr]; push_cast; ring

/-- **No action means every plaquette closes.** -/
theorem no_action_iff (hβ : 0 < β) (U : LatticeConfig 2 L) :
    wilsonAction 2 L β U = 0 ↔ ∀ x : LatticeSite L, ∀ μ ν : Fin 4, μ < ν → plaquetteHolonomy U x μ ν = 1 := by
  rw [action_is_square, mul_eq_zero, or_iff_right (by positivity : β / 2 ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg fun x _ => Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => gapSq_nonneg _]
  constructor
  · intro h x μ ν hμ
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => gapSq_nonneg _).mp (h x (mem_univ x)) μ (mem_univ μ)
    exact gapSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun ν _ => gapSq_nonneg _).mp h1 ν (mem_filter.mpr ⟨mem_univ ν, hμ⟩))
  · intro h x _
    exact Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν hν => gapSq_eq_zero.mpr (h x μ ν (mem_filter.mp hν).2)

end Lattice

/-! ### Ours: the force on itself -/

/-- **The square makes the field act on itself, and only through what does not commute**: two constant links `U`, `V` crossing in a plaquette cost `4 |u × v|²`, `u`, `v` their colour parts. -/
theorem self_force (U V : SUN 2) :
    gapSq (U * V * U⁻¹ * V⁻¹) = 4 * ((c2 U * c3 V - c3 U * c2 V) ^ 2 + (c3 U * c1 V - c1 U * c3 V) ^ 2 + (c1 U * c2 V - c2 U * c1 V) ^ 2) := by
  have hU := sum_sq U
  have hV := sum_sq V
  rw [gapSq_eq]
  simp only [c0_mul, c1_mul, c2_mul, c3_mul, c0_inv, c1_inv, c2_inv, c3_inv]
  linear_combination (-2 * (c0 V ^ 2 + c1 V ^ 2 + c2 V ^ 2 + c3 V ^ 2)) * hU - 2 * hV

/-- No force on itself exactly when the two links commute: the case of light. -/
theorem no_self_force_iff (U V : SUN 2) : gapSq (U * V * U⁻¹ * V⁻¹) = 0 ↔ U * V = V * U := by
  rw [gapSq_eq_zero]
  constructor <;> intro h
  · calc U * V = U * V * U⁻¹ * V⁻¹ * (V * U) := by group
      _ = V * U := by rw [h, one_mul]
  · rw [h]; group

end RH.SharedLink

end
