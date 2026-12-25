import Vendor.Whole.Dec25.HurwitzGauge.SymmetricGap

/-!
# A lower bound of the spectral ratio from a dominating kernel and a plane of trial functions

`K ≤ Kc` are continuous kernels, `0 ≤ K`, and the operator of `Kc` has norm at most `lc`. On the plane spanned by `χ/σ` and `Pχ/σ`,
`σ ≥ m > 0`, the operator of `K` is known: `χ/σ ↦ lc a₀ σχ`, `Pχ/σ ↦ lc a₁ σPχ`, and `∫ P χ² = 0`.

* **`ratio_ge_of_plane`**: then `HasRatio (kerOp μ K) r` gives `m² κ ≤ r` for every `κ ≤ a₀, a₁`.

The plane has a vector orthogonal to the top eigenvector `Ω` of `K`, whatever `Ω` is; and the top eigenvalue of `K` is at most `lc`.
So nothing about `Ω` has to be known. No positivity of either operator is used.

Used by name: `HasRatio`, `inner_kerOp`, `inner_cls`, `cls_act`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.FixedBox

open MeasureTheory Filter RH.TransferOperator

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

theorem ic {f : X → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The top eigenvalue of a kernel is at most the norm of a kernel that dominates it. -/
theorem top_le {K Kc : C(X × X, ℝ)} (h0 : ∀ p, 0 ≤ K p) (hle : ∀ p, K p ≤ Kc p) {lc lam : ℝ}
    (hc : ∀ g : L2 μ, ‖kerOp μ Kc g‖ ≤ lc * ‖g‖) {Ω : L2 μ} (h1 : ‖Ω‖ = 1) (hΩ : kerOp μ K Ω = lam • Ω) : lam ≤ lc := by
  have e1 : lam = ∫ p, K p * (Ω p.1 * Ω p.2) ∂(μ.prod μ) := by
    rw [← inner_kerOp, hΩ, inner_smul_right, real_inner_self_eq_norm_sq, h1]; ring
  have hab : (|Ω| : L2 μ) =ᵐ[μ] fun x => |Ω x| := Lp.coeFn_abs Ω
  have e2 : inner ℝ (|Ω| : L2 μ) (kerOp μ Kc |Ω|) = ∫ p, Kc p * (|Ω p.1| * |Ω p.2|) ∂(μ.prod μ) := by
    rw [inner_kerOp]
    refine integral_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae_eq_comp hab,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp hab] with p h1 h2
    simp only [Function.comp_apply] at h1 h2
    rw [h1, h2]
  have hi := integrable_L2 μ Ω
  have j1 : Integrable (fun p : X × X => K p * (Ω p.1 * Ω p.2)) (μ.prod μ) := integrable_form μ K Ω Ω
  have j2 : Integrable (fun p : X × X => Kc p * (|Ω p.1| * |Ω p.2|)) (μ.prod μ) :=
    (hi.abs.mul_prod hi.abs).bdd_mul (c := ‖Kc‖) Kc.continuous.aestronglyMeasurable
      (Eventually.of_forall fun p => Kc.norm_coe_le_norm p)
  have h2 : lam ≤ inner ℝ (|Ω| : L2 μ) (kerOp μ Kc |Ω|) := by
    rw [e1, e2]
    refine integral_mono j1 j2 fun p => ?_
    simp only
    rw [← abs_mul]
    calc K p * (Ω p.1 * Ω p.2) ≤ K p * |Ω p.1 * Ω p.2| := mul_le_mul_of_nonneg_left (le_abs_self _) (h0 p)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hle p) (abs_nonneg _)
  have h3 : ‖(|Ω| : L2 μ)‖ = 1 := by rw [norm_abs_eq_norm, h1]
  have h4 := real_inner_le_norm (|Ω| : L2 μ) (kerOp μ Kc |Ω|)
  have h5 := hc |Ω|
  rw [h3] at h4 h5
  linarith

/-- **The spectral ratio is at least the share of the dominating kernel that a plane of trial functions keeps.** -/
theorem ratio_ge_of_plane {K Kc : C(X × X, ℝ)} (h0 : ∀ p, 0 ≤ K p) (hle : ∀ p, K p ≤ Kc p) {lc : ℝ} (hlc : 0 < lc)
    (hc : ∀ g : L2 μ, ‖kerOp μ Kc g‖ ≤ lc * ‖g‖) {χ P σ : C(X, ℝ)} {m : ℝ} (hm : 0 < m) (hσ : ∀ x, m ≤ σ x)
    {ψ₀ ψ₁ : C(X, ℝ)} (hψ₀ : ∀ x, ψ₀ x = χ x / σ x) (hψ₁ : ∀ x, ψ₁ x = P x * χ x / σ x) {a₀ a₁ κ : ℝ}
    (hκ : 0 < κ) (hκ₀ : κ ≤ a₀) (hκ₁ : κ ≤ a₁)
    (ha₀ : ∀ x, act μ K ψ₀ x = lc * a₀ * (σ x * χ x)) (ha₁ : ∀ x, act μ K ψ₁ x = lc * a₁ * (σ x * (P x * χ x)))
    (ho : ∫ x, P x * χ x ^ 2 ∂μ = 0) (hX₀ : 0 < ∫ x, χ x ^ 2 ∂μ) (hX₁ : 0 < ∫ x, P x ^ 2 * χ x ^ 2 ∂μ) {r : ℝ}
    (hr : HasRatio (kerOp μ K) r) : m ^ 2 * κ ≤ r := by
  obtain ⟨lam, Ω, hl, hΩ1, hΩ, hf⟩ := hr
  have hlam : lam ≤ lc := top_le μ h0 hle hc hΩ1 hΩ
  set X₀ := ∫ x, χ x ^ 2 ∂μ
  set X₁ := ∫ x, P x ^ 2 * χ x ^ 2 ∂μ
  -- a vector of the plane orthogonal to `Ω`
  obtain ⟨a, b, hab, horth⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * inner ℝ Ω (cls μ ψ₀) + b * inner ℝ Ω (cls μ ψ₁) = 0 := by
    by_cases h : inner ℝ Ω (cls μ ψ₀) = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [h]; ring⟩
    · exact ⟨-inner ℝ Ω (cls μ ψ₁), inner ℝ Ω (cls μ ψ₀), Or.inr h, by ring⟩
  set f : L2 μ := a • cls μ ψ₀ + b • cls μ ψ₁ with hfd
  have hfo : inner ℝ Ω f = 0 := by rw [hfd, inner_add_right, inner_smul_right, inner_smul_right, horth]
  have hT : kerOp μ K f = a • cls μ (act μ K ψ₀) + b • cls μ (act μ K ψ₁) := by
    rw [hfd, map_add, map_smul, map_smul, cls_act, cls_act]
  have hs : ∀ x, σ x ≠ 0 := fun x => (hm.trans_le (hσ x)).ne'
  have cχ := χ.continuous
  have cP := P.continuous
  have i1 : Integrable (fun x => χ x ^ 2) μ := ic μ (cχ.pow 2)
  have i2 : Integrable (fun x => P x * χ x ^ 2) μ := ic μ (cP.mul (cχ.pow 2))
  have i3 : Integrable (fun x => P x ^ 2 * χ x ^ 2) μ := ic μ ((cP.pow 2).mul (cχ.pow 2))
  -- the form
  have hform : inner ℝ f (kerOp μ K f) = lc * (a ^ 2 * a₀ * X₀ + b ^ 2 * a₁ * X₁) := by
    have g : ∀ {u v : C(X, ℝ)} {F : X → ℝ}, (∀ x, u x * v x = F x) → inner ℝ (cls μ u) (cls μ v) = ∫ x, F x ∂μ :=
      fun {u v F} h => by rw [inner_cls]; exact integral_congr_ae (Eventually.of_forall h)
    have g00 : inner ℝ (cls μ ψ₀) (cls μ (act μ K ψ₀)) = lc * a₀ * X₀ := by
      rw [g (F := fun x => lc * a₀ * χ x ^ 2) fun x => by rw [hψ₀, ha₀]; have := hs x; field_simp, integral_const_mul]
    have g01 : inner ℝ (cls μ ψ₀) (cls μ (act μ K ψ₁)) = 0 := by
      rw [g (F := fun x => lc * a₁ * (P x * χ x ^ 2)) fun x => by rw [hψ₀, ha₁]; have := hs x; field_simp, integral_const_mul,
        ho, mul_zero]
    have g10 : inner ℝ (cls μ ψ₁) (cls μ (act μ K ψ₀)) = 0 := by
      rw [g (F := fun x => lc * a₀ * (P x * χ x ^ 2)) fun x => by rw [hψ₁, ha₀]; have := hs x; field_simp, integral_const_mul,
        ho, mul_zero]
    have g11 : inner ℝ (cls μ ψ₁) (cls μ (act μ K ψ₁)) = lc * a₁ * X₁ := by
      rw [g (F := fun x => lc * a₁ * (P x ^ 2 * χ x ^ 2)) fun x => by rw [hψ₁, ha₁]; have := hs x; field_simp, integral_const_mul]
    rw [hT, hfd]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, g00, g01, g10, g11, conj_trivial]
    ring
  -- the norm
  set J := a ^ 2 * X₀ + b ^ 2 * X₁ with hJ
  have hJ0 : 0 < J := by
    rcases hab with h | h
    · have := mul_pos (pow_pos (abs_pos.2 h) 2) hX₀
      rw [sq_abs] at this
      have h2 := mul_nonneg (sq_nonneg b) hX₁.le
      linarith
    · have := mul_pos (pow_pos (abs_pos.2 h) 2) hX₁
      rw [sq_abs] at this
      have h2 := mul_nonneg (sq_nonneg a) hX₀.le
      linarith
  have hnorm : m ^ 2 * ‖f‖ ^ 2 ≤ J := by
    set ψ : C(X, ℝ) := a • ψ₀ + b • ψ₁ with hψ
    have hfψ : f = cls μ ψ := by
      rw [hfd, hψ]
      exact ((ContinuousMap.toLp 2 μ ℝ).map_add _ _ |>.trans (by rw [map_smul, map_smul]; rfl)).symm
    have h1 : ‖f‖ ^ 2 = ∫ x, ψ x * ψ x ∂μ := by rw [hfψ, ← real_inner_self_eq_norm_sq, inner_cls]
    have h2 : J = ∫ x, (a + b * P x) ^ 2 * χ x ^ 2 ∂μ := by
      have e : ∀ x, (a + b * P x) ^ 2 * χ x ^ 2 = a ^ 2 * χ x ^ 2 + 2 * a * b * (P x * χ x ^ 2) + b ^ 2 * (P x ^ 2 * χ x ^ 2) :=
        fun x => by ring
      have j1 : Integrable (fun x => a ^ 2 * χ x ^ 2) μ := i1.const_mul _
      have j2 : Integrable (fun x => 2 * a * b * (P x * χ x ^ 2)) μ := i2.const_mul _
      have j3 : Integrable (fun x => b ^ 2 * (P x ^ 2 * χ x ^ 2)) μ := i3.const_mul _
      have j4 : Integrable (fun x => a ^ 2 * χ x ^ 2 + 2 * a * b * (P x * χ x ^ 2)) μ := j1.add j2
      simp only [e]
      rw [integral_add j4 j3, integral_add j1 j2, integral_const_mul, integral_const_mul, integral_const_mul, ho]
      ring
    rw [h1, h2, ← integral_const_mul]
    refine integral_mono (ic μ (continuous_const.mul (ψ.continuous.mul ψ.continuous)))
      (ic μ (((continuous_const.add (continuous_const.mul cP)).pow 2).mul (cχ.pow 2))) fun x => ?_
    have h3 : ψ x = (a + b * P x) * χ x / σ x := by
      show a * ψ₀ x + b * ψ₁ x = _
      rw [hψ₀, hψ₁]; ring
    have h4 : 0 < σ x := hm.trans_le (hσ x)
    have h5 : m ^ 2 ≤ σ x ^ 2 := pow_le_pow_left₀ hm.le (hσ x) 2
    simp only
    rw [h3]
    have h6 : m ^ 2 * ((a + b * P x) * χ x / σ x * ((a + b * P x) * χ x / σ x)) =
        m ^ 2 / σ x ^ 2 * ((a + b * P x) ^ 2 * χ x ^ 2) := by field_simp
    rw [h6]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 h5)
  -- the ratio
  have h1 : lc * (κ * J) ≤ inner ℝ f (kerOp μ K f) := by
    rw [hform]
    refine mul_le_mul_of_nonneg_left ?_ hlc.le
    have a1 := mul_le_mul_of_nonneg_right hκ₀ (mul_nonneg (sq_nonneg a) hX₀.le)
    have a2 := mul_le_mul_of_nonneg_right hκ₁ (mul_nonneg (sq_nonneg b) hX₁.le)
    rw [hJ]; linarith
  have h2 : inner ℝ f (kerOp μ K f) ≤ r * lam * ‖f‖ ^ 2 := by
    calc _ ≤ ‖f‖ * ‖kerOp μ K f‖ := real_inner_le_norm _ _
      _ ≤ ‖f‖ * (r * lam * ‖f‖) := mul_le_mul_of_nonneg_left (hf f hfo) (norm_nonneg f)
      _ = _ := by ring
  have h3 : 0 < r * lam * ‖f‖ ^ 2 := lt_of_lt_of_le (by positivity) (h1.trans h2)
  have hf2 : 0 ≤ ‖f‖ ^ 2 := sq_nonneg _
  have hr0 : 0 < r := by
    by_contra hcon
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hl.le) hf2
    linarith
  have h4 : r * lam * ‖f‖ ^ 2 ≤ r * lc * ‖f‖ ^ 2 := by gcongr
  have h5 : lc * (κ * J) * m ^ 2 ≤ r * lc * J := by
    calc _ ≤ r * lc * ‖f‖ ^ 2 * m ^ 2 := mul_le_mul_of_nonneg_right (h1.trans (h2.trans h4)) (sq_nonneg _)
      _ = r * lc * (m ^ 2 * ‖f‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)
  refine le_of_mul_le_mul_right ?_ (mul_pos hlc hJ0)
  linarith

end RH.FixedBox

#print axioms RH.FixedBox.ratio_ge_of_plane
