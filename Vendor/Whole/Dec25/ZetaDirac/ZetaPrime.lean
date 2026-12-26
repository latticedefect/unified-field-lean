import Vendor.Whole.Dec25.ZetaDirac.WeightExact

/-!
# What the tree knows about `ζ′(ρ)`, joined to the normalised Hilbert–Pólya metric (2026-12-26)

Tom: "Search and wire it", "Search all folders for ζ′(ρ) bounds, moments, sums; join hits to hpForm_span_zeta".

`WeightExact.hpForm_span_zeta`: normalised at the archimedean place, the Hilbert–Pólya metric of Laugesen's operator is
`∑ |b_γ|² |ζ′(½ + iγ)|`. A search of every folder for `ζ′(ρ)` (derivatives of `ζ`, `ξ`, `Ξ` at zeros; Gonek–Hejhal; Mertens,
whose explicit formula carries `1/ζ′(ρ)`; residues; simple zeros; sums over zeros) finds no bound or moment of `|ζ′(ρ)|`
as such. What is there:

* Zeta23's Theorem A (`Zeta23.thmA0`, proved), already joined in `SimpleZeros.third_chainFree`; its Theorems B and C
  (the 1/2 and 3/4 forms) are stated in its docstrings, and their `Final.lean` is not in the tree;
* `PrimeErrors.mertensSqrt` (RH ⇒ `M(x) = O(x^{1/2+ε})`) and `PrimeErrors.InvZeta` (`1/ζ`, Lindelöf right of the line):
  both reached through a zero-free region, with no explicit formula over the zeros, so `1/ζ′(ρ)` does not appear;
* Gonek–Hejhal: Sage receipts and reading notes, no Lean statement.

So the two joins this module writes are built from the tree's own pieces:

* **`zeta_deriv_ne_zero_iff`**: at a nontrivial zero, Zeta23's multiplicity is one iff `ζ′(ρ) ≠ 0`;
* **`third_positive`** (on Mathlib's `RiemannHypothesis`): for every `ε > 0` and all large `T`, at least
  `(1/3 - 2ε) N(T, 2T)` zeros with `T < γ ≤ 2T` have `ζ′(½ + iγ) ≠ 0`, and on the span of their eigenfunctions the
  normalised metric `∑ |b_γ|² |ζ′(½ + iγ)|` is positive definite (`third_chainFree` with `hpForm_span_zeta`);
* **`norm_zeta_deriv_le`**: `|ζ′(½ + iγ)| · (γ² + ¼)/2 ≤ K e^{(π/4 - y)|γ|} ((γ/2)²)^{1/8}` at every real zero with `|γ| ≥ 1`, for each
  `0 ≤ y < π/4` (`XiDecay.krein_weight_le` divided by the lower bound on `|Γℝ|` from `log_norm_Gammaℝ_sq`), and so
  **`norm_zeta_deriv_subexp`**: `|ζ′(½ + iγ)| ≤ K_δ e^{δ|γ|}` for every `δ > 0`.

**What it teaches.** The decomposition of the metric is sharp in rate: the archimedean factor `A(γ) ≈ |γ|^{7/4} e^{-π|γ|/4}`
carries the whole exponential decay of the weights, and what is left, `|ζ′(ρ)|`, grows more slowly than any exponential.
So the normalised metric degenerates against nothing exponential; whether it degenerates at all is whether `|ζ′(ρ)|`
has zeros (multiple zeros of `ζ`) or tends to zero along a subsequence, and the tree's Zeta23 rules out the first on a
third of every window. The classical link to Mertens, `M(x) = ∑ x^ρ/(ρ ζ′(ρ))`, would make the inverse weights `1/|ζ′(ρ)|`
the Fourier coefficients of `μ`; it needs the residue form of the explicit formula for `1/ζ`, which the tree does not have.
-/

namespace RH.ZetaDirac

open Complex MeasureTheory Filter Topology Set
open RH.Thesis.Polya

noncomputable section

/-! ### Simple zeros are the zeros with `ζ′ ≠ 0` -/

theorem zeta_deriv_ne_zero_iff {ρ : ℂ} (hρ : Zeta23.IsNontrivialZero ρ) :
    Zeta23.zeroMult ρ = 1 ↔ deriv riemannZeta ρ ≠ 0 := by
  rw [zeroMult_eq_one_iff hρ, deriv_xiLine_zOf hρ]
  have hρ1 : ρ ≠ 1 := hρ.not_trivial.2
  have hG : Gammaℝ ρ ≠ 0 := Gammaℝ_ne_zero_of_re_pos hρ.2.1
  have h0 : ρ ≠ 0 := by
    intro h; have := hρ.2.1; rw [h] at this; simp at this
  have h1' : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1
  constructor
  · intro h hz; exact h (by rw [hz]; ring)
  · intro h
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero h0 h1') two_ne_zero) hG) h) I_ne_zero

/-! ### A third of the normalised weights is positive -/

/-- **On RH, at least a third of each window carries positive normalised weight.** -/
theorem third_positive (hRH : RiemannHypothesis) : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∃ S : Finset ℝ,
    (∀ γ ∈ S, xiLine γ = 0 ∧ T < γ ∧ γ ≤ 2 * T ∧ deriv riemannZeta (1 / 2 + γ * I) ≠ 0) ∧
    (1 / 3 - 2 * ε) * (Zeta23.Ncount T (2 * T) : ℝ) ≤ S.card ∧
    ∀ b : ℝ → ℂ, (∃ γ ∈ S, b γ ≠ 0) →
      0 < (∑ γ ∈ S, ((‖b γ‖ ^ 2 * ‖deriv riemannZeta (1 / 2 + γ * I)‖ : ℝ) : ℂ)).re := by
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := third_chainFree ε hε
  refine ⟨T₀, fun T hT => ?_⟩
  have hcount := hT₀ T hT
  rw [chainFree_eq] at hcount
  set C := Zeta23.zerosIn T (2 * T) ∩ {ρ | Zeta23.zeroMult ρ = 1} with hC
  have hfin : C.Finite := (zerosIn_finite T (2 * T)).subset inter_subset_left
  -- on RH every point of `C` is `½ + i Im ρ`
  have hline : ∀ ρ ∈ C, ρ = 1 / 2 + (ρ.im : ℂ) * I := by
    intro ρ hρ
    have hz : Zeta23.IsNontrivialZero ρ := hρ.1.1
    have hre : ρ.re = 1 / 2 := hRH ρ hz.1 hz.not_trivial.1 hz.not_trivial.2
    apply Complex.ext <;> simp [hre]
  set S := hfin.toFinset.image Complex.im with hSdef
  have hinj : InjOn Complex.im (hfin.toFinset : Set ℂ) := by
    intro ρ hρ σ hσ h
    rw [Set.Finite.coe_toFinset] at hρ hσ
    rw [hline ρ hρ, hline σ hσ, h]
  have hcard : S.card = C.ncard := by
    rw [hSdef, Finset.card_image_of_injOn hinj, Set.ncard_eq_toFinset_card C hfin]
  have hmem : ∀ γ ∈ S, ∃ ρ ∈ C, ρ.im = γ := by
    intro γ hγ
    rw [hSdef, Finset.mem_image] at hγ
    obtain ⟨ρ, hρ, rfl⟩ := hγ
    exact ⟨ρ, (Set.Finite.mem_toFinset hfin).mp hρ, rfl⟩
  have hprop : ∀ γ ∈ S, xiLine γ = 0 ∧ T < γ ∧ γ ≤ 2 * T ∧ deriv riemannZeta (1 / 2 + γ * I) ≠ 0 := by
    intro γ hγ
    obtain ⟨ρ, hρC, rfl⟩ := hmem γ hγ
    have hz : Zeta23.IsNontrivialZero ρ := hρC.1.1
    have hρeq := hline ρ hρC
    refine ⟨?_, hρC.1.2.1, hρC.1.2.2, ?_⟩
    · have hxi : RH.Thesis.Xi.xi ρ = 0 := (RH.Thesis.Xi.xi_zero_iff ρ).mpr hz
      have := RH.Plans.FillDeBruijn.xiLine_zOf hxi
      rw [hρeq, zOf_line] at this
      exact this
    · rw [← hρeq]
      exact (zeta_deriv_ne_zero_iff hz).mp hρC.2
  refine ⟨S, hprop, by rw [hcard]; exact hcount, fun b hb => ?_⟩
  rw [Complex.re_sum]
  simp only [Complex.ofReal_re]
  obtain ⟨γ₀, hγ₀, hb₀⟩ := hb
  have hterm : ∀ γ ∈ S, 0 ≤ ‖b γ‖ ^ 2 * ‖deriv riemannZeta (1 / 2 + γ * I)‖ := fun γ _ => by positivity
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hterm hγ₀)
  have h1 : 0 < ‖b γ₀‖ := norm_pos_iff.mpr hb₀
  have h2 : 0 < ‖deriv riemannZeta (1 / 2 + γ₀ * I)‖ := norm_pos_iff.mpr (hprop γ₀ hγ₀).2.2.2
  positivity

/-! ### The arithmetic weights grow more slowly than any exponential -/

theorem log_cosh_le (x : ℝ) : Real.log (Real.cosh x) ≤ |x| := by
  have hc : 0 < Real.cosh x := Real.cosh_pos x
  have h : Real.cosh x ≤ Real.exp |x| := by
    rw [Real.cosh_eq]
    have h1 : Real.exp x ≤ Real.exp |x| := Real.exp_le_exp.mpr (le_abs_self x)
    have h2 : Real.exp (-x) ≤ Real.exp |x| := Real.exp_le_exp.mpr (neg_le_abs x)
    linarith
  calc Real.log (Real.cosh x) ≤ Real.log (Real.exp |x|) := Real.log_le_log hc h
    _ = |x| := Real.log_exp _

/-- A lower bound on `|Γℝ(½ + iγ)|` for `|γ| ≥ 1`, from `log_norm_Gammaℝ_sq`. -/
theorem norm_Gammaℝ_ge {γ : ℝ} (hγ : 1 ≤ |γ|) :
    Real.exp (Real.log (2 * Real.pi) / 4 - Real.pi * |γ| / 4 - Real.log ((γ / 2) ^ 2) / 8 - 6) ≤
      ‖Gammaℝ (1 / 2 + γ * I)‖ := by
  have h := log_norm_Gammaℝ_sq hγ
  have hG : 0 < ‖Gammaℝ (1 / 2 + γ * I)‖ :=
    norm_pos_iff.mpr (Gammaℝ_ne_zero_of_re_pos (by simp))
  have hcosh := log_cosh_le (Real.pi * γ)
  rw [abs_mul, abs_of_pos Real.pi_pos] at hcosh
  have hγ2 : 1 ≤ γ ^ 2 := by nlinarith [sq_abs γ, abs_nonneg γ]
  have h12 : 12 / γ ^ 2 ≤ 12 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hsq : Real.log (‖Gammaℝ (1 / 2 + γ * I)‖ ^ 2) = 2 * Real.log ‖Gammaℝ (1 / 2 + γ * I)‖ := by
    rw [Real.log_pow]; push_cast; ring
  rw [hsq, abs_le] at h
  refine (Real.le_log_iff_exp_le hG).mp ?_
  linarith [h.1]

/-- **`|ζ′(½ + iγ)| · (γ² + ¼)/2 ≤ K e^{(π/4 - y)|γ|} ((γ/2)²)^{1/8}`** at every real zero with `|γ| ≥ 1`, for `0 ≤ y < π/4`. -/
theorem norm_zeta_deriv_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < Real.pi / 4) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ γ : ℝ, xiLine γ = 0 → 1 ≤ |γ| →
      ‖deriv riemannZeta (1 / 2 + γ * I)‖ * ((γ ^ 2 + 1 / 4) / 2) ≤
        K * Real.exp ((Real.pi / 4 - y) * |γ| + Real.log ((γ / 2) ^ 2) / 8) := by
  obtain ⟨C, hC0, hC⟩ := krein_weight_le hy0 hy1
  refine ⟨C * Real.exp (6 - Real.log (2 * Real.pi) / 4), by positivity, fun γ hγ h1 => ?_⟩
  have hw := hC γ hγ
  rw [krein_weight_eq hγ] at hw
  have hlow := norm_Gammaℝ_ge h1
  set E := Real.log (2 * Real.pi) / 4 - Real.pi * |γ| / 4 - Real.log ((γ / 2) ^ 2) / 8 - 6 with hE
  set z := ‖deriv riemannZeta (1 / 2 + γ * I)‖ with hz
  set q := (γ ^ 2 + 1 / 4) / 2 with hq
  have hq0 : 0 < q := by positivity
  have hz0 : 0 ≤ z := norm_nonneg _
  -- `z q e^E ≤ z q |Γℝ| ≤ C e^{-y|γ|}`
  have h2 : z * q * Real.exp E ≤ C * Real.exp (-y * |γ|) := by
    calc z * q * Real.exp E ≤ z * q * ‖Gammaℝ (1 / 2 + γ * I)‖ :=
          mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = q * ‖Gammaℝ (1 / 2 + γ * I)‖ * z := by ring
      _ ≤ C * Real.exp (-y * |γ|) := hw
  have hexp : C * Real.exp (-y * |γ|) =
      C * Real.exp (6 - Real.log (2 * Real.pi) / 4) *
        Real.exp ((Real.pi / 4 - y) * |γ| + Real.log ((γ / 2) ^ 2) / 8) * Real.exp E := by
    rw [mul_assoc (C * _), ← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2; rw [hE]; ring
  rw [hexp] at h2
  have hE0 : 0 < Real.exp E := Real.exp_pos E
  calc z * q = z * q * Real.exp E / Real.exp E := by field_simp
    _ ≤ C * Real.exp (6 - Real.log (2 * Real.pi) / 4) *
          Real.exp ((Real.pi / 4 - y) * |γ| + Real.log ((γ / 2) ^ 2) / 8) * Real.exp E / Real.exp E :=
        div_le_div_of_nonneg_right h2 hE0.le
    _ = _ := by field_simp

/-- **`|ζ′(½ + iγ)| ≤ K_δ e^{δ|γ|}`** at every real zero with `|γ| ≥ 1`, for each `δ > 0`: after the archimedean factor
nothing exponential is left. -/
theorem norm_zeta_deriv_subexp {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ γ : ℝ, xiLine γ = 0 → 1 ≤ |γ| → ‖deriv riemannZeta (1 / 2 + γ * I)‖ ≤ K * Real.exp (δ * |γ|) := by
  set y := max 0 (Real.pi / 4 - δ / 2) with hy
  have hy0 : 0 ≤ y := le_max_left _ _
  have hy1 : y < Real.pi / 4 := max_lt (by positivity) (by linarith)
  have hrate : Real.pi / 4 - y ≤ δ / 2 := by
    have := le_max_right 0 (Real.pi / 4 - δ / 2); rw [← hy] at this; linarith
  obtain ⟨K, hK0, hK⟩ := norm_zeta_deriv_le hy0 hy1
  -- `log((γ/2)²)/8 = log|γ/2|/4 ≤ (δ|γ/2| - 1 - log δ)/4 ≤ δ|γ|/2 + c`, from `log x ≤ x - 1` at `δx`
  set c := (-1 - Real.log δ) / 4 with hc
  refine ⟨K * Real.exp c * 8, by positivity, fun γ hγ h1 => ?_⟩
  have hb := hK γ hγ h1
  have hq : 1 / 8 ≤ (γ ^ 2 + 1 / 4) / 2 := by nlinarith [sq_nonneg γ]
  have hlog : Real.log ((γ / 2) ^ 2) / 8 ≤ δ * |γ| / 2 + c := by
    have hpos : 0 < |γ / 2| := by rw [abs_div, abs_two]; linarith
    have hl := Real.log_le_sub_one_of_pos (show 0 < δ * |γ / 2| by positivity)
    rw [Real.log_mul hδ.ne' hpos.ne'] at hl
    have e : Real.log ((γ / 2) ^ 2) = 2 * Real.log |γ / 2| := by
      rw [← sq_abs, Real.log_pow]; push_cast; ring
    rw [e, hc]
    have : |γ / 2| = |γ| / 2 := by rw [abs_div, abs_two]
    rw [this] at hl ⊢
    nlinarith [mul_nonneg hδ.le (abs_nonneg γ)]
  have hexp : Real.exp ((Real.pi / 4 - y) * |γ| + Real.log ((γ / 2) ^ 2) / 8) ≤ Real.exp c * Real.exp (δ * |γ|) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_right hrate (abs_nonneg γ)
    linarith
  have hz0 : 0 ≤ ‖deriv riemannZeta (1 / 2 + γ * I)‖ := norm_nonneg _
  calc ‖deriv riemannZeta (1 / 2 + γ * I)‖
      ≤ 8 * (‖deriv riemannZeta (1 / 2 + γ * I)‖ * ((γ ^ 2 + 1 / 4) / 2)) := by nlinarith
    _ ≤ 8 * (K * (Real.exp c * Real.exp (δ * |γ|))) :=
        mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hexp hK0)) (by norm_num)
    _ = K * Real.exp c * 8 * Real.exp (δ * |γ|) := by ring

end

end RH.ZetaDirac
