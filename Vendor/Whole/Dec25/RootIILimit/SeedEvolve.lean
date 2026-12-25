import Vendor.Whole.Dec25.RootIILimit.SeedCollapse

/-!
# The lowest state of every time, carried to the time `0`: estimates with explicit constants for the Gowdy couplings

`v₀`: the lowest state of `n + 1` uncoupled points. All bounds are in `x = (n + 1)³/(ħ Z ħ n)`.

* `overlap_phase`, `overlap_ge`: two unit vectors with a large overlap differ by a phase.
* **`uniformSeeds_overlap`**: if the seeds are uniformly continuous for **some** phases `θ`, the modulus of the overlap of the lowest state of the time `σ'`, carried to `σ`, with
  the lowest state of the time `σ` is near `1` for `σ'` near `σ`, uniformly in `n`. No phase is in this condition: it is the test of `UniformSeeds`.
* **`evolve_ground`**: `‖V τ σ v₀ − v₀‖² ≤ K e^{2R} R/L · x` for times in `[−R, R]`, `K` depending only on the waves.
* **`ground_near`**: `‖vac_τ − ⟪v₀, vac_τ⟫ v₀‖² ≤ K e^{2R} x²`.

Used by name: `ham_dom`, `gRen_eps`, `gRen_rate` (`Root/`), `lam_shift`, `gap_zero`, `gap_le_enN` (`SeedGap.lean`). New: the statements above. `Root.flow_decouples_dom` and
`flow_decouples_form` (`Decouple.lean`) bound the same difference for later times only; here both signs of the time are needed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

/-! ## 1. Phases -/

section vectors

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem norm_sub_sq_unit {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) : ‖a - b‖ ^ 2 = 2 - 2 * (⟪a, b⟫_ℂ).re := by
  have := @norm_sub_sq ℂ _ _ _ _ a b
  rw [ha, hb] at this
  rw [this]
  show 1 ^ 2 - 2 * (⟪a, b⟫_ℂ).re + 1 ^ 2 = _
  ring

/-- **With the phase of the overlap taken off, the distance is `2 − 2 |overlap|`.** -/
theorem overlap_phase {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a - Complex.exp (((-Complex.arg ⟪a, b⟫_ℂ : ℝ) : ℂ) * Complex.I) • b‖ ^ 2 = 2 - 2 * ‖⟪a, b⟫_ℂ‖ := by
  rw [norm_sub_sq_unit ha (by rw [norm_smul, norm_phase, one_mul, hb]), inner_smul_right]
  have h := Complex.norm_mul_exp_arg_mul_I ⟪a, b⟫_ℂ
  have e : Complex.exp (((-Complex.arg ⟪a, b⟫_ℂ : ℝ) : ℂ) * Complex.I) * ⟪a, b⟫_ℂ = (‖⟪a, b⟫_ℂ‖ : ℂ) := by
    generalize ⟪a, b⟫_ℂ = z at h ⊢
    calc Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) * z = Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I) * (‖z‖ * Complex.exp (Complex.arg z * Complex.I)) := by rw [h]
      _ = ‖z‖ * Complex.exp (((-Complex.arg z : ℝ) : ℂ) * Complex.I + Complex.arg z * Complex.I) := by rw [mul_left_comm, ← Complex.exp_add]
      _ = _ := by push_cast; rw [neg_mul, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [e, Complex.ofReal_re]

/-- Two unit vectors near one line have a large overlap. -/
theorem overlap_ge {a b v : E} (hb : ‖b‖ = 1) (hv : ‖v‖ = 1) (ha : ‖a‖ = 1) {α β : ℂ} (hα : ‖α‖ ≤ 1) (hβ : ‖β‖ ≤ 1) {δ₁ δ₂ : ℝ}
    (h1 : ‖a - α • v‖ ≤ δ₁) (h2 : ‖b - β • v‖ ≤ δ₂) : 1 - 2 * δ₁ - 2 * δ₂ ≤ ‖⟪a, b⟫_ℂ‖ := by
  have hvv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have e : conj α * β = ⟪a, b⟫_ℂ - (⟪a - α • v, b⟫_ℂ + conj α * ⟪v, b - β • v⟫_ℂ) := by
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hvv]; ring
  have k1 : ‖⟪a - α • v, b⟫_ℂ‖ ≤ δ₁ := (norm_inner_le_norm _ _).trans (by rw [hb, mul_one]; exact h1)
  have k2 : ‖conj α * ⟪v, b - β • v⟫_ℂ‖ ≤ δ₂ := by
    rw [norm_mul, RCLike.norm_conj]
    have : ‖⟪v, b - β • v⟫_ℂ‖ ≤ δ₂ := (norm_inner_le_norm (𝕜 := ℂ) v (b - β • v)).trans (by rw [hv, one_mul]; exact h2)
    exact (mul_le_of_le_one_left (norm_nonneg _) hα).trans this
  have k3 : ‖α‖ * ‖β‖ ≤ ‖⟪a, b⟫_ℂ‖ + (δ₁ + δ₂) := by
    rw [← RCLike.norm_conj α, ← norm_mul, e]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans (add_le_add k1 k2)))
  have k4 : 1 - δ₁ ≤ ‖α‖ := by
    have := norm_sub_norm_le a (α • v); rw [ha, norm_smul, hv, mul_one] at this; linarith
  have k5 : 1 - δ₂ ≤ ‖β‖ := by
    have := norm_sub_norm_le b (β • v); rw [hb, norm_smul, hv, mul_one] at this; linarith
  nlinarith [mul_nonneg (sub_nonneg.2 hα) (sub_nonneg.2 hβ)]

end vectors

variable {κ : Type*} (T : WaveSystem κ)

/-- **The test of `UniformSeeds` without the phases.** -/
theorem uniformSeeds_overlap {g : ℕ → ℝ → ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : Laws V) {θ : ℕ → ℝ → ℝ}
    (H : UniformSeeds (seed T g V θ)) (σ η : ℝ) (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ σ', |σ' - σ| < δ →
      1 - η ≤ ‖⟪vac T (n + 1) (eps_nonneg g n σ), V n σ σ' (vac T (n + 1) (eps_nonneg g n σ'))⟫_ℂ‖ := by
  obtain ⟨δ, h1, h2⟩ := H σ (min 1 η) (lt_min one_pos hη)
  refine ⟨δ, h1, ?_⟩
  filter_upwards [h2] with n hn σ' hσ
  have k := hn σ' hσ
  have n1 : ∀ s, ‖seed T g V θ n s‖ = 1 := fun s => by rw [seed, LinearIsometryEquiv.norm_map, norm_latRef]
  have e : ‖⟪seed T g V θ n σ, seed T g V θ n σ'⟫_ℂ‖ = ‖⟪vac T (n + 1) (eps_nonneg g n σ), V n σ σ' (vac T (n + 1) (eps_nonneg g n σ'))⟫_ℂ‖ := by
    have e1 : seed T g V θ n σ' = V n 0 σ (V n σ σ' (latRef T g θ n σ')) :=
      (congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S (latRef T g θ n σ')) (hV.2 n σ' σ 0)).symm
    rw [e1, seed, LinearIsometryEquiv.inner_map_map, latRef, latRef, map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, norm_phase,
      norm_phase, one_mul, one_mul]
  rw [← e]
  have k2 := norm_sub_sq_unit (n1 σ) (n1 σ')
  have k3 := Complex.re_le_norm ⟪seed T g V θ n σ, seed T g V θ n σ'⟫_ℂ
  have k4 : ‖seed T g V θ n σ - seed T g V θ n σ'‖ ^ 2 ≤ 1 * η := by
    rw [pow_two]
    exact mul_le_mul (k.trans (min_le_left _ _)) (k.trans (min_le_right _ _)) (norm_nonneg _) zero_le_one
  linarith

/-! ## 2. The lowest state of uncoupled points under the evolution -/

/-- The lowest state of `n + 1` uncoupled points. -/
def v₀ (n : ℕ) : HN (n + 1) := vac T (n + 1) le_rfl

theorem norm_v₀ (n : ℕ) : ‖v₀ T n‖ = 1 := norm_vac _ _ _

/-- The size that has to be small. -/
def xN (Z : ℝ → ℕ → ℝ) (ħ : ℝ) (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ 3 / (ħ * Z ħ n)

/-- **The evolution moves the lowest state of the uncoupled points little**, in either direction of the time. -/
theorem evolve_ground : ∃ K : ℝ, 0 ≤ K ∧ ∀ {Z : ℝ → ℕ → ℝ} {ħ L : ℝ} (n : ℕ), 0 < ħ * Z ħ n → 0 < L → ∀ {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)},
    IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V → ∀ R : ℝ, 0 ≤ R → ∀ τ ∈ Icc (-R) R, ∀ σ ∈ Icc (-R) R,
      ‖V τ σ (v₀ T n) - v₀ T n‖ ^ 2 ≤ K * (Real.exp (2 * R) * R / L) * xN Z ħ n := by
  set e₀ := lamN T 1 0 0 with he₀
  have he0 : 0 ≤ e₀ := ManyPoints.lam_nonneg T le_rfl
  set K₁ := 16 * (1 + e₀) + e₀ / π ^ 2 with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨2 * K₁, by positivity, fun {Z ħ L} n hn hL V hV R hR τ hτ σ hσ => ?_⟩
  obtain ⟨γ, -, hγ⟩ := gap_zero T
  have hl0 := (hγ n).2
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN1 : 1 ≤ N := by rw [hN]; linarith [Nat.cast_nonneg (α := ℝ) n]
  set v := v₀ T n with hv
  have nv : ‖v‖ = 1 := norm_v₀ T n
  obtain ⟨hd, hham⟩ := (isGround_iff_ham T (n + 1) le_rfl _).1 (isGround_vac T (n + 1) le_rfl)
  obtain ⟨φ, c, e1, e2, -, e4, e5⟩ := ham_dom T (n + 1) ⟨v, hd⟩
  have hham' : ham T (n + 1) le_rfl ⟨v, hd⟩ = ((N * e₀ : ℝ) : ℂ) • v := by rw [← hl0]; exact hham
  -- the size of the coupling on the lowest state
  have hφ : ‖φ‖ ^ 2 = 1 + N * e₀ := by
    have k1 : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) φ
    have k2 : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, nv]; simp
    rw [← k1, e2, e1, hham', inner_add_right, inner_smul_right]
    show (((N * e₀ : ℝ) : ℂ) * ⟪v, v⟫_ℂ + ⟪v, v⟫_ℂ).re = _
    rw [k2, mul_one, Complex.add_re, Complex.ofReal_re, Complex.one_re, add_comm]
  have hφ1 : ‖φ‖ ≤ (1 + e₀) * N := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hφ]
    have k1 : 1 + N * e₀ ≤ (1 + e₀) * N := by nlinarith
    have k2 : 1 ≤ (1 + e₀) * N := by nlinarith
    nlinarith
  have hc : ‖c‖ ≤ 16 * (1 + e₀) * N ^ 2 := by
    refine e4.trans ?_
    have : (16 : ℝ) * ((n + 1 : ℕ) : ℝ) * ‖φ‖ ≤ 16 * N * ((1 + e₀) * N) := by
      push_cast
      exact mul_le_mul_of_nonneg_left hφ1 (by positivity)
    exact this.trans (le_of_eq (by ring))
  set B := K₁ * (Real.exp (2 * R) / (2 * L)) * xN Z ħ n with hB
  set f : ℝ → ℂ := fun t => ⟪v, V t σ v⟫_ℂ with hf
  have hder : ∀ t ∈ Icc (-R) R, ∃ f' : ℂ, HasDerivAt f f' t ∧ ‖f'‖ ≤ B := fun t ht => by
    obtain ⟨h, h1⟩ := hV.schrodinger σ v ⟨v, hd⟩ t
    obtain ⟨h', e6⟩ := e5 (eps_nonneg (gRen Z ħ) n t)
    refine ⟨_, h1, ?_⟩
    set ε := eps (gRen Z ħ) n t with hε
    have hε0 : 0 ≤ ε := eps_nonneg _ _ _
    have e7 : ham T (n + 1) (eps_nonneg (gRen Z ħ) n t) ⟨v, h⟩ = ((N * e₀ : ℝ) : ℂ) • v + (ε : ℂ) • c := by rw [← hham']; exact e6
    have e8 : ⟪ham T (n + 1) (eps_nonneg (gRen Z ħ) n t) ⟨v, h⟩, V t σ v⟫_ℂ - (lamN T (n + 1) 0 ε : ℝ) * ⟪v, V t σ v⟫_ℂ =
        (ε : ℂ) * ⟪c, V t σ v⟫_ℂ - ((lamN T (n + 1) 0 ε - N * e₀ : ℝ) : ℂ) * ⟪v, V t σ v⟫_ℂ := by
      rw [e7, inner_add_left, inner_smul_left, inner_smul_left, Complex.conj_ofReal, Complex.conj_ofReal]
      push_cast
      ring
    have s1 := lam_shift T hε0 n
    rw [hl0] at s1
    have s2 : 0 ≤ lamN T (n + 1) 0 ε - N * e₀ := by
      have := (lamN_bounds T (n + 1) le_rfl hε0 0).1; rw [hl0] at this; linarith
    have nV : ‖V t σ v‖ = 1 := by rw [LinearIsometryEquiv.norm_map, nv]
    have k1 : ‖⟪c, V t σ v⟫_ℂ‖ ≤ 16 * (1 + e₀) * N ^ 2 := (norm_inner_le_norm _ _).trans (by rw [nV, mul_one]; exact hc)
    have k2 : ‖⟪v, V t σ v⟫_ℂ‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by rw [nV, nv, mul_one])
    have k3 : ‖(ε : ℂ) * ⟪c, V t σ v⟫_ℂ - ((lamN T (n + 1) 0 ε - N * e₀ : ℝ) : ℂ) * ⟪v, V t σ v⟫_ℂ‖ ≤ ε * (K₁ * N ^ 2) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hε0, Real.norm_of_nonneg s2]
      have a1 := mul_le_mul_of_nonneg_left k1 hε0
      have a2 : (lamN T (n + 1) 0 ε - N * e₀) * ‖⟪v, V t σ v⟫_ℂ‖ ≤ ε * (N ^ 2 * (e₀ / π ^ 2)) := by
        refine (mul_le_of_le_one_right s2 k2).trans (s1.trans ?_)
        have : N ≤ N ^ 2 := by nlinarith
        gcongr
      calc _ ≤ ε * (16 * (1 + e₀) * N ^ 2) + ε * (N ^ 2 * (e₀ / π ^ 2)) := add_le_add a1 a2
        _ = _ := by rw [hK₁]; ring
    have hr : rate L (gRen Z ħ) (cCl ħ) n t = ħ * Z ħ n * N / (2 * L) := gRen_rate n hn hL t
    have hr0 : 0 ≤ ħ * Z ħ n * N / (2 * L) := by positivity
    rw [e8, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, hr, Real.norm_of_nonneg hr0]
    refine (mul_le_mul_of_nonneg_left k3 hr0).trans ?_
    have hε1 : ε ≤ Real.exp (2 * R) / (ħ * Z ħ n) ^ 2 := by
      rw [hε, gRen_eps n hn.le]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith [ht.1])) (sq_nonneg _)
    calc ħ * Z ħ n * N / (2 * L) * (ε * (K₁ * N ^ 2)) ≤ ħ * Z ħ n * N / (2 * L) * (Real.exp (2 * R) / (ħ * Z ħ n) ^ 2 * (K₁ * N ^ 2)) := by gcongr
      _ = B := by
        rw [hB, xN, ← hN]
        have hy := hn.ne'
        generalize ħ * Z ħ n = y at hy ⊢
        field_simp
  choose! f' hf' hb using hder
  have hmv := (convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := B) (fun t ht => (hf' t ht).hasDerivWithinAt) hb hσ hτ
  have hfσ : f σ = 1 := by
    show ⟪v, V σ σ v⟫_ℂ = 1
    rw [hV.refl]
    show ⟪v, v⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K, nv]; simp
  rw [hfσ] at hmv
  have hB0 : 0 ≤ B := by
    have : 0 ≤ xN Z ħ n := by rw [xN]; positivity
    positivity
  have hdist : ‖τ - σ‖ ≤ 2 * R := by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hτ.1, hτ.2, hσ.1, hσ.2]
  have k1 : ‖f τ - 1‖ ≤ B * (2 * R) := hmv.trans (mul_le_mul_of_nonneg_left hdist hB0)
  rw [norm_sub_rev, norm_sub_sq_unit nv (by rw [LinearIsometryEquiv.norm_map, nv])]
  have k2 : 1 - (f τ).re ≤ ‖f τ - 1‖ := by
    have := (abs_le.1 (Complex.abs_re_le_norm (f τ - 1))).1
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  have k3 : 2 * (B * (2 * R)) = 2 * K₁ * (Real.exp (2 * R) * R / L) * xN Z ħ n := by rw [hB]; field_simp
  show 2 - 2 * (f τ).re ≤ _
  linarith

/-- **The lowest state of the time `τ` is near the line of that of the uncoupled points.** -/
theorem ground_near : ∃ K : ℝ, 0 ≤ K ∧ ∀ {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (n : ℕ), 0 < ħ * Z ħ n → ∀ R τ : ℝ, τ ∈ Icc (-R) R →
    ‖vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ) - ⟪v₀ T n, vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ)⟫_ℂ • v₀ T n‖ ^ 2 ≤
      K * Real.exp (2 * R) * xN Z ħ n ^ 2 := by
  obtain ⟨γ, hγ0, hγ⟩ := gap_zero T
  have he0 : 0 ≤ lamN T 1 0 0 := ManyPoints.lam_nonneg T le_rfl
  refine ⟨lamN T 1 0 0 / π ^ 2 / γ, by positivity, fun {Z ħ} n hn R τ hτ => ?_⟩
  set ε := eps (gRen Z ħ) n τ with hε
  have hε0 : 0 ≤ ε := eps_nonneg _ _ _
  obtain ⟨q, h1, h2⟩ := enN_vac T n hε0
  have k1 := gap_le_enN T n le_rfl q
  rw [h1] at k1
  -- the energy without the coupling is at most that with it
  have k2 : enN T n 0 q ≤ lamN T (n + 1) 0 ε - lamN T (n + 1) 0 0 := by
    have a1 : enN T n ε q = enN T n 0 q + ε * (∫ z, coupling z * ‖embN (n + 1) q z‖ ^ 2 ∂muN (n + 1)) - (lamN T (n + 1) 0 ε - lamN T (n + 1) 0 0) * ‖embN (n + 1) q‖ ^ 2 := by
      rw [enN, enN, energyN, energyN]; ring
    have a2 : 0 ≤ ∫ z, coupling z * ‖embN (n + 1) q z‖ ^ 2 ∂muN (n + 1) :=
      integral_nonneg fun z => mul_nonneg (coupling_nonneg (n + 1) z) (by positivity)
    rw [h1, norm_vac, h2] at a1
    have := mul_nonneg hε0 a2
    rw [h1] at this
    linarith
  have k3 := lam_shift T hε0 n
  have k4 : γ * ‖vac T (n + 1) hε0 - ⟪v₀ T n, vac T (n + 1) hε0⟫_ℂ • v₀ T n‖ ^ 2 ≤ ε * (((n : ℝ) + 1) * (lamN T 1 0 0 / π ^ 2)) :=
    ((mul_le_mul_of_nonneg_right (hγ n).1 (sq_nonneg _)).trans k1).trans (k2.trans k3)
  have hN1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have k5 : ε * ((n : ℝ) + 1) ≤ Real.exp (2 * R) * xN Z ħ n ^ 2 := by
    rw [hε, gRen_eps n hn.le, xN, div_pow, ← pow_mul, div_mul_eq_mul_div, ← mul_div_assoc]
    have a1 : Real.exp (-2 * τ) ≤ Real.exp (2 * R) := Real.exp_le_exp.2 (by linarith [hτ.1])
    have a2 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ (3 * 2) := le_self_pow₀ hN1 (by norm_num)
    gcongr
  have k6 : ‖vac T (n + 1) hε0 - ⟪v₀ T n, vac T (n + 1) hε0⟫_ℂ • v₀ T n‖ ^ 2 ≤ ε * (((n : ℝ) + 1) * (lamN T 1 0 0 / π ^ 2)) / γ := by
    rw [le_div_iff₀ hγ0, mul_comm]; exact k4
  refine k6.trans ?_
  calc ε * (((n : ℝ) + 1) * (lamN T 1 0 0 / π ^ 2)) / γ = lamN T 1 0 0 / π ^ 2 / γ * (ε * ((n : ℝ) + 1)) := by ring
    _ ≤ lamN T 1 0 0 / π ^ 2 / γ * (Real.exp (2 * R) * xN Z ħ n ^ 2) := by gcongr
    _ = _ := by ring

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.uniformSeeds_overlap
#print axioms RH.GravityLaw.RootIILimit.evolve_ground
#print axioms RH.GravityLaw.RootIILimit.ground_near
