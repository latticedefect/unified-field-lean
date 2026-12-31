import Vendor.Whole.Dec30.EinsteinLimit.ClassicalForce

/-!
# The force of the lattice varies little with a short step

`R(z, δ) = lf z δ − δ` is what the force of a neighbour adds to the linear wave. It is of second order in the step `δ`, and so is its variation.

* `Ord Δ W C k f g`: two values `f`, `g` of one quantity are of the order `Δ^k`, and their difference is at most `C Δ^{k−1} W`. The relation passes to sums and products.
* **`rem_lip`**: for `Im z, Im z' ≥ μ` and steps `δ`, `δ'` of length at most `Δ ≤ min(1, μ/2)`: `‖R(z, δ) − R(z', δ')‖ ≤ remK μ · Δ (‖δ − δ'‖ + Δ ‖z − z'‖)`, with `remK μ`
  explicit.
* **`force_deriv_le`**: the derivative of the force of the two neighbours along moving points, minus its linear part, is at most `remK μ · Δ (‖w₊‖ + ‖w₋‖ + 2Δ‖ζ‖)`.

Used by name: `rho_lip` (`Dist.lean`), `lf`, `cc_add`, `im_ge`, `inv_im_near` (`ClassicalForce.lean`), `rho_one`, `one_le_cc` (`RootIILimit/ConeGrad.lean`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter RH.GravityLaw.RootIILimit

open scoped Topology ComplexConjugate

/-! ## 1. Orders in the length of the step -/

/-- Two values of a quantity of the order `Δ^k` whose difference is at most `C Δ^{k−1} W`. -/
def Ord (Δ W C : ℝ) (k : ℕ) (f g : ℂ) : Prop := ‖f‖ ≤ C * Δ ^ k ∧ ‖g‖ ≤ C * Δ ^ k ∧ Δ * ‖f - g‖ ≤ C * Δ ^ k * W

section ord

variable {Δ W C D : ℝ} {k l : ℕ} {f g f' g' : ℂ}

theorem Ord.mul (hΔ : 0 ≤ Δ) (hW : 0 ≤ W) (hC : 0 ≤ C) (hD : 0 ≤ D) (h : Ord Δ W C k f g) (h' : Ord Δ W D l f' g') : Ord Δ W (2 * (C * D)) (k + l) (f * f') (g * g') := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  have p : 0 ≤ C * D * Δ ^ (k + l) := by positivity
  have e : C * Δ ^ k * (D * Δ ^ l) = C * D * Δ ^ (k + l) := by rw [pow_add]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul]
    have := mul_le_mul a1 b1 (norm_nonneg _) (by positivity)
    rw [e] at this
    linarith
  · rw [norm_mul]
    have := mul_le_mul a2 b2 (norm_nonneg _) (by positivity)
    rw [e] at this
    linarith
  · have e2 : f * f' - g * g' = (f - g) * f' + g * (f' - g') := by ring
    have h1 : ‖f * f' - g * g'‖ ≤ ‖f - g‖ * ‖f'‖ + ‖g‖ * ‖f' - g'‖ := by
      rw [e2, ← norm_mul, ← norm_mul]; exact norm_add_le _ _
    have h2 := mul_le_mul a3 b1 (norm_nonneg _) (by positivity)
    have h3 := mul_le_mul a2 b3 (mul_nonneg hΔ (norm_nonneg _)) (by positivity)
    calc Δ * ‖f * f' - g * g'‖ ≤ Δ * (‖f - g‖ * ‖f'‖ + ‖g‖ * ‖f' - g'‖) := mul_le_mul_of_nonneg_left h1 hΔ
      _ = Δ * ‖f - g‖ * ‖f'‖ + ‖g‖ * (Δ * ‖f' - g'‖) := by ring
      _ ≤ C * Δ ^ k * W * (D * Δ ^ l) + C * Δ ^ k * (D * Δ ^ l * W) := add_le_add h2 h3
      _ = 2 * (C * Δ ^ k * (D * Δ ^ l)) * W := by ring
      _ = _ := by rw [e]; ring

theorem Ord.add (hΔ : 0 ≤ Δ) (h : Ord Δ W C k f g) (h' : Ord Δ W D k f' g') : Ord Δ W (C + D) k (f + f') (g + g') := by
  obtain ⟨a1, a2, a3⟩ := h
  obtain ⟨b1, b2, b3⟩ := h'
  refine ⟨(norm_add_le _ _).trans (by linarith), (norm_add_le _ _).trans (by linarith), ?_⟩
  rw [add_sub_add_comm]
  have := mul_le_mul_of_nonneg_left (norm_add_le (f - g) (f' - g')) hΔ
  linarith

theorem Ord.smul (c : ℂ) (h : Ord Δ W C k f g) : Ord Δ W (‖c‖ * C) k (c * f) (c * g) := by
  obtain ⟨a1, a2, a3⟩ := h
  have hc := norm_nonneg c
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left a1 hc
  · rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left a2 hc
  · rw [← mul_sub, norm_mul]
    have := mul_le_mul_of_nonneg_left a3 hc
    linarith

theorem Ord.lower (hΔ : 0 ≤ Δ) (hΔ1 : Δ ≤ 1) (hW : 0 ≤ W) (hC : 0 ≤ C) (h : Ord Δ W C (k + 1) f g) : Ord Δ W C k f g := by
  have p : C * Δ ^ (k + 1) ≤ C * Δ ^ k := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hΔ hΔ1 (Nat.le_succ k)) hC
  exact ⟨h.1.trans p, h.2.1.trans p, h.2.2.trans (mul_le_mul_of_nonneg_right p hW)⟩

theorem Ord.conj (h : Ord Δ W C k f g) : Ord Δ W C k (conj f) (conj g) := by
  obtain ⟨a1, a2, a3⟩ := h
  refine ⟨by rwa [Complex.norm_conj], by rwa [Complex.norm_conj], ?_⟩
  rwa [← map_sub, Complex.norm_conj]

end ord

/-! ## 2. The remainder of the force -/

/-- A bound for the inverse heights and their variation. -/
def hgtB (μ : ℝ) : ℝ := 2 / μ + 4 / μ ^ 2

/-- The constant of `rem_lip`. -/
def remK (μ : ℝ) : ℝ := 2 * (4 * hgtB μ ^ 2 * (1 + 2 * hgtB μ)) + 2 * hgtB μ

theorem hgtB_nonneg {μ : ℝ} (hμ : 0 < μ) : 0 ≤ hgtB μ := by unfold hgtB; positivity

theorem remK_nonneg {μ : ℝ} (hμ : 0 < μ) : 0 ≤ remK μ := by have := hgtB_nonneg hμ; unfold remK; positivity

theorem ord_inv {z z' : ℂ} {μ Δ W : ℝ} (hμ : 0 < μ) (hz : μ / 2 ≤ z.im) (hz' : μ / 2 ≤ z'.im) (hW : Δ * ‖z - z'‖ ≤ W) (hΔ : 0 ≤ Δ) :
    Ord Δ W (hgtB μ) 0 ((z.im : ℝ) : ℂ)⁻¹ ((z'.im : ℝ) : ℂ)⁻¹ := by
  have hh := half_pos hμ
  have hW0 : 0 ≤ W := (mul_nonneg hΔ (norm_nonneg _)).trans hW
  have b : ∀ w : ℂ, μ / 2 ≤ w.im → ‖((w.im : ℝ) : ℂ)⁻¹‖ ≤ hgtB μ * Δ ^ 0 := fun w hw => by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hh.le.trans hw), pow_zero, mul_one]
    refine (inv_anti₀ hh hw).trans ?_
    rw [hgtB, inv_div]
    exact le_add_of_nonneg_right (by positivity)
  refine ⟨b z hz, b z' hz', ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (inv_im_near hh hz hz') hΔ
  rw [pow_zero, mul_one]
  have h2 : Δ * (‖z - z'‖ / (μ / 2) ^ 2) = 4 / μ ^ 2 * (Δ * ‖z - z'‖) := by field_simp; ring
  rw [h2] at h1
  have h3 := mul_le_mul_of_nonneg_left hW (show 0 ≤ 4 / μ ^ 2 by positivity)
  have h4 : 0 ≤ 2 / μ * W := by positivity
  rw [hgtB]
  linarith

/-- **The remainder of the force is Lipschitz, with a constant of the size of the step.** -/
theorem rem_lip {z z' δ δ' : ℂ} {μ Δ : ℝ} (hμ : 0 < μ) (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1) (hΔμ : Δ ≤ μ / 2) (hz : μ ≤ z.im) (hz' : μ ≤ z'.im) (hδ : ‖δ‖ ≤ Δ) (hδ' : ‖δ'‖ ≤ Δ) :
    ‖(lf z δ - δ) - (lf z' δ' - δ')‖ ≤ remK μ * Δ * (‖δ - δ'‖ + Δ * ‖z - z'‖) := by
  set W := ‖δ - δ'‖ + Δ * ‖z - z'‖ with hW
  set B := hgtB μ with hB
  have hB0 : 0 ≤ B := hgtB_nonneg hμ
  have n1 := norm_nonneg (δ - δ')
  have n2 := norm_nonneg (z - z')
  have hW0 : 0 ≤ W := by positivity
  have h1 := im_ge hz (hδ.trans hΔμ)
  have h1' := im_ge hz' (hδ'.trans hΔμ)
  -- the ingredients
  have oδ : Ord Δ W 1 1 δ δ' := ⟨by simpa using hδ, by simpa using hδ', by
    rw [one_mul, pow_one]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hΔ.le⟩
  have i1 : Ord Δ W B 0 ((z.im : ℝ) : ℂ)⁻¹ ((z'.im : ℝ) : ℂ)⁻¹ := ord_inv hμ (by linarith) (by linarith) (le_add_of_nonneg_left n1) hΔ.le
  have i2 : Ord Δ W B 0 (((z + δ).im : ℝ) : ℂ)⁻¹ (((z' + δ').im : ℝ) : ℂ)⁻¹ := ord_inv hμ h1 h1' (by
    have h2 : ‖z + δ - (z' + δ')‖ ≤ ‖z - z'‖ + ‖δ - δ'‖ := by rw [add_sub_add_comm]; exact norm_add_le _ _
    have h3 := mul_le_mul_of_nonneg_left h2 hΔ.le
    have h4 := mul_le_mul_of_nonneg_right hΔ1 n1
    linarith) hΔ.le
  -- the argument of `rho`
  have oc := ((oδ.mul hΔ.le hW0 zero_le_one zero_le_one oδ.conj).mul hΔ.le hW0 (by norm_num) (by positivity) (i1.mul hΔ.le hW0 hB0 hB0 i2)).smul (1 / 2 : ℂ)
  have ec : ∀ w ε : ℂ, (1 / 2 : ℂ) * (ε * conj ε * (((w.im : ℝ) : ℂ)⁻¹ * (((w + ε).im : ℝ) : ℂ)⁻¹)) = ((cc (w, w + ε) - 1 : ℝ) : ℂ) := fun w ε => by
    rw [cc_add, add_sub_cancel_left, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [ec, ec] at oc
  have hcc : (1 : ℝ) ≤ cc (z, z + δ) := one_le_cc ⟨hμ.trans_le hz, (half_pos hμ).trans_le h1⟩
  have hcc' : (1 : ℝ) ≤ cc (z', z' + δ') := one_le_cc ⟨hμ.trans_le hz', (half_pos hμ).trans_le h1'⟩
  have oρ : Ord Δ W (‖(1 / 2 : ℂ)‖ * (2 * (2 * (1 * 1) * (2 * (B * B))))) (1 + 1 + (0 + 0)) ((rho (cc (z, z + δ)) - 1 : ℝ) : ℂ) ((rho (cc (z', z' + δ')) - 1 : ℝ) : ℂ) := by
    have r : ∀ c : ℝ, 1 ≤ c → ‖((rho c - 1 : ℝ) : ℂ)‖ ≤ ‖((c - 1 : ℝ) : ℂ)‖ := fun c hc => by
      rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      simpa only [rho_one] using rho_lip hc le_rfl
    refine ⟨(r _ hcc).trans oc.1, (r _ hcc').trans oc.2.1, le_trans (mul_le_mul_of_nonneg_left ?_ hΔ.le) oc.2.2⟩
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
    exact rho_lip hcc hcc'
  -- the quadratic term
  have oq := ((oδ.mul hΔ.le hW0 zero_le_one zero_le_one oδ).mul hΔ.le hW0 (by norm_num) hB0 i2).smul (Complex.I / 2)
  have oE := oδ.add hΔ.le (oq.lower (k := 1) hΔ.le hΔ1 hW0 (by positivity))
  have oP := (oρ.mul hΔ.le hW0 (by positivity) (by positivity) oE).lower (k := 2) hΔ.le hΔ1 hW0 (by positivity)
  have oR := (oP.add hΔ.le oq).2.2
  have er : ∀ w ε : ℂ, lf w ε - ε = ((rho (cc (w, w + ε)) - 1 : ℝ) : ℂ) * (ε + Complex.I / 2 * (ε * ε * (((w + ε).im : ℝ) : ℂ)⁻¹)) + Complex.I / 2 * (ε * ε *
      (((w + ε).im : ℝ) : ℂ)⁻¹) := fun w ε => by
    rw [lf]; push_cast; ring
  rw [← er, ← er] at oR
  have ek : 2 * (‖(1 / 2 : ℂ)‖ * (2 * (2 * (1 * 1) * (2 * (B * B)))) * (1 + ‖Complex.I / 2‖ * (2 * (2 * (1 * 1) * B)))) + ‖Complex.I / 2‖ * (2 * (2 * (1 * 1) * B)) = remK μ := by
    rw [remK, ← hB, norm_div, norm_div, Complex.norm_I, norm_one, Complex.norm_ofNat]
    ring
  rw [ek] at oR
  refine le_of_mul_le_mul_left (oR.trans (le_of_eq ?_)) hΔ
  ring

/-! ## 3. The derivative of the force -/

/-- **The derivative of the force of the two neighbours along moving points is the linear wave, up to a small multiple of the variation.** -/
theorem force_deriv_le {z ζ δ₁ δ₂ w₁ w₂ F' : ℂ} {μ Δ : ℝ} (hμ : 0 < μ) (hΔ1 : Δ ≤ 1) (hΔμ : Δ ≤ μ / 2) (hz : μ < z.im) (h₁ : ‖δ₁‖ < Δ) (h₂ : ‖δ₂‖ < Δ)
    (hF : HasDerivAt (fun s : ℝ => lf (z + s * ζ) (δ₁ + s * w₁) + lf (z + s * ζ) (δ₂ + s * w₂)) F' 0) :
    ‖F' - (w₁ + w₂)‖ ≤ remK μ * Δ * (‖w₁‖ + ‖w₂‖ + 2 * Δ * ‖ζ‖) := by
  have hΔ : 0 < Δ := (norm_nonneg _).trans_lt h₁
  have hl : ∀ w : ℂ, HasDerivAt (fun s : ℝ => (s : ℂ) * w) w 0 := fun w => by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const w
  have hR : HasDerivAt (fun s : ℝ => (lf (z + s * ζ) (δ₁ + s * w₁) - (δ₁ + s * w₁)) + (lf (z + s * ζ) (δ₂ + s * w₂) - (δ₂ + s * w₂))) (F' - (w₁ + w₂)) 0 := by
    refine (hF.sub (((hl w₁).const_add δ₁).add ((hl w₂).const_add δ₂))).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have cont : ∀ x w : ℂ, ContinuousAt (fun s : ℝ => x + s * w) 0 := fun x w => by fun_prop
  have k1 : ∀ᶠ s : ℝ in 𝓝 0, ‖δ₁ + s * w₁‖ < Δ := (cont δ₁ w₁).norm.eventually_lt continuousAt_const (by simpa using h₁)
  have k2 : ∀ᶠ s : ℝ in 𝓝 0, ‖δ₂ + s * w₂‖ < Δ := (cont δ₂ w₂).norm.eventually_lt continuousAt_const (by simpa using h₂)
  have k3 : ∀ᶠ s : ℝ in 𝓝 0, μ < (z + s * ζ).im := continuousAt_const.eventually_lt (Complex.continuous_im.continuousAt.comp (cont z ζ)) (by simpa using hz)
  refine hR.le_of_lip' (mul_nonneg (mul_nonneg (remK_nonneg hμ) hΔ.le) (by positivity)) ?_
  filter_upwards [k1, k2, k3] with s s1 s2 s3
  have l1 := rem_lip hμ hΔ hΔ1 hΔμ s3.le hz.le s1.le h₁.le
  have l2 := rem_lip hμ hΔ hΔ1 hΔμ s3.le hz.le s2.le h₂.le
  rw [add_sub_cancel_left, add_sub_cancel_left, norm_mul, norm_mul, Complex.norm_real] at l1 l2
  simp only [Complex.ofReal_zero, zero_mul, add_zero, sub_zero]
  rw [add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add l1 l2).trans (le_of_eq ?_))
  ring

end RH.GravityLaw.EinsteinLimit
