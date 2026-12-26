import Vendor.Whole.Dec25.ZetaDirac.GoodHeights
import Vendor.Whole.Dec25.ZetaDirac.SimpleZeros
import Vendor.Whole.Dec25.ZetaDirac.WeightExact
import Vendor.Whole.Dec24.PrimeErrors.MertensSqrt
import OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle

/-!
# Mertens' explicit formula, from the Riesz mean (2026-12-26)

Tom: "Build Perron for 1/ζ and the good heights", "the reize mean".

**`mertens_explicit`**: if every zero of `ζ` on the line is simple, there are heights `T_j ∈ [j + 8, j + 9]` such that for
every `N ≥ 1`
`∑_{|γ| < T_j} κ(ρ) ((N + 1)^{ρ+1} − N^{ρ+1}) / ζ′(ρ) → M(N) + 2 − L(N)`,
`κ(ρ) = 1/(ρ(ρ + 1))`, `L(N) = (1/2π) ∫ ζ(s)⁻¹ κ(s)((N+1)^{s+1} − N^{s+1}) dt` on `Re s = −½`. Since
`((N + 1)^{ρ+1} − N^{ρ+1})/(ρ + 1) = ∫_N^{N+1} x^ρ dx`, the terms are the residues `x^ρ/(ρ ζ′(ρ))` of `MertensResidue`,
averaged over `x ∈ [N, N + 1]`: `M(N) = lim ∑ (∫_N^{N+1} x^ρ dx)/(ρ ζ′(ρ)) − 2 + L(N)`.

The three inputs, all in the tree, joined here:
* **Perron for `1/ζ`, Riesz form**: `RH.PrimeErrors.mertens_perron`, `M(N) = (1/2π) ∫ ζ⁻¹ κ ((N+1)^{s+1} − N^{s+1})` on
  `Re s = 2`, absolutely convergent (the Riesz mean of order one at `N + 1` minus at `N`): no truncated Perron formula;
* **good heights**: `inv_zeta_good_heights` (`GoodHeights.lean`, Titchmarsh 14.16 on `RH.riemann_hypothesis`), carried
  across the line by the functional equation (`inv_zeta_reflect`: `|1/ζ(s)| ≤ C |1/ζ(1 − s)|` on `−½ ≤ Re s ≤ ½`,
  `|Im s| ≥ 1`, from `riemannZeta_one_sub`, `|Γ(u + iτ)| ≥ Γ(u)|Γ(½ + iτ)|/√π` (`norm_Gamma_ge`, Euler's product) and
  `|cos(x + iy)| ≥ |sinh y|`);
* **the rectangle**: OpenAI's `Rectangle.residues` on `[−½, 2] × [−T, T]`, residues `1/ζ(0) = −2` at `0`
  (`mertensIntegrand_residue_zero`) and `κ(ρ)((N+1)^{ρ+1} − N^{ρ+1})/ζ′(ρ)` at a simple zero (`mertensIntegrand_residue_rho`).

The hypothesis that the zeros are simple is named (`AllZerosSimple`); RH is the tree's theorem.
-/

namespace RH.ZetaDirac

open Complex MeasureTheory Filter Topology Set
open RH.PrimeErrors (mertensIntegrand recip recip_eq)
open SelbergZeros.Perron (line κ avg factor)
open SelbergZeros.Zeta (regularized height)
open OAI.NumberTheory.ExtendedRiemannHypothesis.Rectangle (boundaryIntegral closedRect innerRect residues
  verticalEdge horizontalEdge xy)

noncomputable section

/-! ### `1/ζ` across the critical line -/

/-- `|sinh y| ≤ |cos(x + iy)|`. -/
theorem abs_sinh_le_norm_cos (x y : ℝ) : |Real.sinh y| ≤ ‖Complex.cos (x + y * I)‖ := by
  rw [Complex.cos_add_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sin,
    ← Complex.ofReal_sinh]
  have e : (Real.cos x : ℂ) * (Real.cosh y : ℂ) - (Real.sin x : ℂ) * (Real.sinh y : ℂ) * I =
      ((Real.cos x * Real.cosh y : ℝ) : ℂ) + ((-(Real.sin x * Real.sinh y) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [e, Complex.norm_add_mul_I, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have h1 := Real.cosh_sq y
  have h2 := Real.cos_sq_add_sin_sq x
  have h3 : (Real.cos x * Real.cosh y) ^ 2 + (-(Real.sin x * Real.sinh y)) ^ 2 =
      Real.sinh y ^ 2 + Real.cos x ^ 2 := by
    linear_combination (Real.cos x ^ 2) * h1 + (Real.sinh y ^ 2) * h2
  rw [h3]
  nlinarith [sq_nonneg (Real.cos x)]

/-- **`Γ(u)|Γ(½ + iτ)| ≤ √π |Γ(u + iτ)|`** for `u ≥ ½`: in Euler's product each factor `|u + j + iτ|/(u + j)` is at most
`|½ + j + iτ|/(½ + j)`. -/
theorem norm_Gamma_ge {u : ℝ} (τ : ℝ) (hu : 1 / 2 ≤ u) :
    Real.Gamma u * ‖Complex.Gamma (1 / 2 + τ * I)‖ ≤ Real.sqrt Real.pi * ‖Complex.Gamma (u + τ * I)‖ := by
  have hu0 : 0 < u := by linarith
  have hterm : ∀ j : ℕ, ‖((1 / 2 : ℂ) + j)‖ * ‖((u : ℂ) + τ * I + j)‖ ≤
      ‖((u : ℂ) + j)‖ * ‖((1 / 2 : ℂ) + τ * I + j)‖ := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have e1 : ‖((1 / 2 : ℂ) + j)‖ = 1 / 2 + j := by
      rw [show ((1 / 2 : ℂ) + j) = ((1 / 2 + j : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have e2 : ‖((u : ℂ) + j)‖ = u + j := by
      rw [show ((u : ℂ) + j) = ((u + j : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have e3 : ‖((u : ℂ) + τ * I + j)‖ = Real.sqrt ((u + j) ^ 2 + τ ^ 2) := by
      rw [show ((u : ℂ) + τ * I + j) = ((u + j : ℝ) : ℂ) + (τ : ℂ) * I by push_cast; ring,
        Complex.norm_add_mul_I]
    have e4 : ‖((1 / 2 : ℂ) + τ * I + j)‖ = Real.sqrt ((1 / 2 + j) ^ 2 + τ ^ 2) := by
      rw [show ((1 / 2 : ℂ) + τ * I + j) = ((1 / 2 + j : ℝ) : ℂ) + (τ : ℂ) * I by push_cast; ring,
        Complex.norm_add_mul_I]
    rw [e1, e2, e3, e4]
    have hL : (1 / 2 + j) * Real.sqrt ((u + j) ^ 2 + τ ^ 2) =
        Real.sqrt ((1 / 2 + j) ^ 2 * ((u + j) ^ 2 + τ ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hR : (u + j) * Real.sqrt ((1 / 2 + j) ^ 2 + τ ^ 2) =
        Real.sqrt ((u + j) ^ 2 * ((1 / 2 + j) ^ 2 + τ ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hL, hR]
    apply Real.sqrt_le_sqrt
    have : (1 / 2 + j) ^ 2 ≤ (u + j) ^ 2 := by nlinarith
    nlinarith [sq_nonneg τ]
  have hnorm : ∀ (n : ℕ) (s : ℂ), 0 < s.re → ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := fun n s hs =>
    Complex.norm_natCast_cpow_of_re_ne_zero n hs.ne'
  have hseq : ∀ n : ℕ, ‖Complex.GammaSeq (u : ℂ) n‖ * ‖Complex.GammaSeq (1 / 2 + τ * I) n‖ ≤
      ‖Complex.GammaSeq (1 / 2 : ℂ) n‖ * ‖Complex.GammaSeq (u + τ * I) n‖ := by
    intro n
    simp only [Complex.GammaSeq, norm_div, norm_mul, norm_prod]
    rw [div_mul_div_comm, div_mul_div_comm]
    have hA : ‖(n : ℂ) ^ (u : ℂ)‖ * ‖((n.factorial : ℕ) : ℂ)‖ * (‖(n : ℂ) ^ (1 / 2 + τ * I)‖ *
        ‖((n.factorial : ℕ) : ℂ)‖) = ‖(n : ℂ) ^ (1 / 2 : ℂ)‖ * ‖((n.factorial : ℕ) : ℂ)‖ *
        (‖(n : ℂ) ^ ((u : ℂ) + τ * I)‖ * ‖((n.factorial : ℕ) : ℂ)‖) := by
      rw [hnorm n _ (by simp; linarith), hnorm n _ (by simp), hnorm n _ (by norm_num), hnorm n _ (by simp; linarith)]
      simp
      ring
    rw [hA]
    refine div_le_div_of_nonneg_left (by positivity) ?_ ?_
    · refine mul_pos (Finset.prod_pos fun j _ => ?_) (Finset.prod_pos fun j _ => ?_)
      · exact norm_pos_iff.mpr (fun h => by have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) j])
      · exact norm_pos_iff.mpr (fun h => by have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) j])
    · rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => hterm j)
  have h1 := (Complex.GammaSeq_tendsto_Gamma (u : ℂ)).norm.mul (Complex.GammaSeq_tendsto_Gamma (1 / 2 + τ * I)).norm
  have h2 := (Complex.GammaSeq_tendsto_Gamma (1 / 2 : ℂ)).norm.mul (Complex.GammaSeq_tendsto_Gamma (u + τ * I)).norm
  have hle := le_of_tendsto_of_tendsto' h1 h2 hseq
  have g1 : ‖Complex.Gamma (u : ℂ)‖ = Real.Gamma u := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.Gamma_pos_of_pos hu0)]
  have g2 : ‖Complex.Gamma (1 / 2 : ℂ)‖ = Real.sqrt Real.pi := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal, Real.Gamma_one_half_eq,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [g1, g2] at hle
  exact hle

/-- **`|Γ(u + iτ) cos(π(u + iτ)/2)| ≥ Γ(u)/√3`** for `u ≥ ½`, `|τ| ≥ 1`. -/
theorem norm_Gamma_mul_cos_ge {u τ : ℝ} (hu : 1 / 2 ≤ u) (hτ : 1 ≤ |τ|) :
    Real.Gamma u / Real.sqrt 3 ≤ ‖Complex.Gamma (u + τ * I) * Complex.cos (Real.pi * (u + τ * I) / 2)‖ := by
  have hG := norm_Gamma_ge τ hu
  have hhalf := CohnElkies.norm_gamma_half_add_imaginary_sq τ
  rw [show (1 / 2 : ℂ) + I * τ = 1 / 2 + τ * I by ring] at hhalf
  set g := ‖Complex.Gamma (1 / 2 + τ * I)‖ with hgdef
  set Γ' := ‖Complex.Gamma (u + τ * I)‖ with hΓ'
  have hcosh : 0 < Real.cosh (Real.pi * τ) := Real.cosh_pos _
  set Q := Real.sqrt (Real.cosh (Real.pi * τ)) with hQ
  have hQ0 : 0 < Q := Real.sqrt_pos.mpr hcosh
  have hg0 : 0 < g := by
    have : 0 < g ^ 2 := by rw [hhalf]; positivity
    exact pos_of_mul_pos_left (by nlinarith [norm_nonneg (Complex.Gamma (1 / 2 + τ * I))] : 0 < g * g) (norm_nonneg _)
  have hgQ : g * Q = Real.sqrt Real.pi := by
    have hsq : (g * Q) ^ 2 = Real.pi := by
      rw [mul_pow, hQ, Real.sq_sqrt hcosh.le, hhalf]; field_simp
    rw [← hsq, Real.sqrt_sq (by positivity)]
  -- `Γ(u) ≤ Q |Γ(u + iτ)|`
  have hΓQ : Real.Gamma u ≤ Q * Γ' := by
    have : Real.Gamma u * g ≤ g * Q * Γ' := by rw [hgQ]; linarith
    nlinarith
  -- the cosine factor
  have hc := abs_sinh_le_norm_cos (Real.pi * u / 2) (Real.pi * τ / 2)
  rw [show ((Real.pi * u / 2 : ℝ) : ℂ) + ((Real.pi * τ / 2 : ℝ) : ℂ) * I = Real.pi * (u + τ * I) / 2 by
    push_cast; ring] at hc
  set S := |Real.sinh (Real.pi * τ / 2)| with hS
  have hS1 : 1 ≤ S := by
    rw [hS, Real.abs_sinh]
    have h1 : 1 ≤ |Real.pi * τ / 2| := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]
      have := Real.pi_gt_three
      nlinarith
    exact h1.trans ((Real.self_le_sinh_iff).mpr (abs_nonneg _))
  have hch : Real.cosh (Real.pi * τ) = 1 + 2 * S ^ 2 := by
    rw [hS, sq_abs, show Real.pi * τ = 2 * (Real.pi * τ / 2) by ring, Real.cosh_two_mul, Real.cosh_sq]; ring
  have hQS : Q ≤ Real.sqrt 3 * S := by
    have h1 : Real.sqrt (1 + 2 * S ^ 2) ≤ Real.sqrt (3 * S ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    have h2 : Real.sqrt (3 * S ^ 2) = Real.sqrt 3 * S := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    rw [hQ, hch]
    exact h1.trans (le_of_eq h2)
  rw [norm_mul]
  have h3 : 0 < Real.sqrt 3 := by positivity
  rw [div_le_iff₀ h3]
  calc Real.Gamma u ≤ Q * Γ' := hΓQ
    _ ≤ Real.sqrt 3 * S * Γ' := mul_le_mul_of_nonneg_right hQS (norm_nonneg _)
    _ ≤ Real.sqrt 3 * ‖Complex.cos (Real.pi * (u + τ * I) / 2)‖ * Γ' := by gcongr
    _ = Γ' * ‖Complex.cos (Real.pi * (u + τ * I) / 2)‖ * Real.sqrt 3 := by ring

theorem exists_Gamma_lower : ∃ c : ℝ, 0 < c ∧ ∀ u ∈ Icc (1 / 2 : ℝ) (3 / 2), c ≤ Real.Gamma u := by
  have hcont : ContinuousOn Real.Gamma (Icc (1 / 2 : ℝ) (3 / 2)) := fun u hu =>
    (Real.differentiableAt_Gamma (fun m h => by
      have := Nat.cast_nonneg (α := ℝ) m; linarith [hu.1])).continuousAt.continuousWithinAt
  obtain ⟨u0, hu0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hcont
  exact ⟨Real.Gamma u0, Real.Gamma_pos_of_pos (by linarith [hu0.1]), fun u hu => hmin hu⟩

/-- **`1/ζ` reflected across the line**: `‖ζ(s)⁻¹‖ ≤ C ‖ζ(1 − s)⁻¹‖` on `−½ ≤ Re s ≤ ½`, `|Im s| ≥ 1`
(`riemannZeta_one_sub`, `norm_Gamma_mul_cos_ge`). -/
theorem inv_zeta_reflect : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 1 / 2 → 1 ≤ |s.im| →
    ‖(riemannZeta s)⁻¹‖ ≤ C * ‖(riemannZeta (1 - s))⁻¹‖ := by
  obtain ⟨c0, hc0, hΓ⟩ := exists_Gamma_lower
  set c : ℝ := 2 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * (c0 / Real.sqrt 3) with hc
  have hcpos : 0 < c := by positivity
  refine ⟨c⁻¹, inv_pos.mpr hcpos, fun s h1 h2 h3 => ?_⟩
  set w : ℂ := 1 - s with hw
  set u : ℝ := 1 - s.re with hu
  set τ : ℝ := -s.im with hτdef
  have hwe : w = (u : ℂ) + τ * I := by apply Complex.ext <;> simp [hw, hu, hτdef]
  have hu1 : 1 / 2 ≤ u := by rw [hu]; linarith
  have hu2 : u ≤ 3 / 2 := by rw [hu]; linarith
  have hτ : 1 ≤ |τ| := by rw [hτdef, abs_neg]; exact h3
  have hw1 : w ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    rw [hwe] at this; simp at this
    rw [this] at hτ; norm_num at hτ
  have hwn : ∀ n : ℕ, w ≠ -n := by
    intro n h
    have := congrArg Complex.re h
    rw [hwe] at this; simp at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hfe := riemannZeta_one_sub hwn hw1
  rw [show 1 - w = s by rw [hw]; ring] at hfe
  have hlow : c * ‖riemannZeta w‖ ≤ ‖riemannZeta s‖ := by
    rw [hfe]
    have hn1 : ‖(2 * (Real.pi : ℂ)) ^ (-w)‖ = (2 * Real.pi) ^ (-u) := by
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      simp [hwe]
    have hn2 : (2 * Real.pi) ^ (-(3 / 2 : ℝ)) ≤ (2 * Real.pi) ^ (-u) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
    have hgc := norm_Gamma_mul_cos_ge hu1 hτ
    rw [← hwe] at hgc
    have hΓu := hΓ u ⟨hu1, hu2⟩
    have hgc' : c0 / Real.sqrt 3 ≤ ‖Complex.Gamma w * Complex.cos (Real.pi * w / 2)‖ :=
      (div_le_div_of_nonneg_right hΓu (Real.sqrt_nonneg 3)).trans hgc
    calc c * ‖riemannZeta w‖ = 2 * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * (c0 / Real.sqrt 3) * ‖riemannZeta w‖ := rfl
      _ ≤ 2 * (2 * Real.pi) ^ (-u) * ‖Complex.Gamma w * Complex.cos (Real.pi * w / 2)‖ * ‖riemannZeta w‖ := by
          gcongr
      _ = ‖2 * (2 * (Real.pi : ℂ)) ^ (-w) * Complex.Gamma w * Complex.cos (Real.pi * w / 2) * riemannZeta w‖ := by
          simp only [norm_mul, hn1]
          rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
          ring
  by_cases hzw : riemannZeta w = 0
  · have : riemannZeta s = 0 := by rw [hfe, hzw, mul_zero]
    simp [this]
    positivity
  · have hpos : 0 < c * ‖riemannZeta w‖ := mul_pos hcpos (norm_pos_iff.mpr hzw)
    rw [norm_inv, norm_inv]
    calc ‖riemannZeta s‖⁻¹ ≤ (c * ‖riemannZeta w‖)⁻¹ := inv_anti₀ hpos hlow
      _ = c⁻¹ * ‖riemannZeta w‖⁻¹ := mul_inv _ _

/-! ### Mertens' integrand on the rectangle -/

/-- `(N + 1)^{s+1} − N^{s+1}`. -/
def mertensDiff (N : ℕ) (s : ℂ) : ℂ := ((N + 1 : ℝ) : ℂ) ^ (s + 1) - ((N : ℝ) : ℂ) ^ (s + 1)

theorem mertensIntegrand_eq (N : ℕ) (s : ℂ) : mertensIntegrand N s = recip s * (κ s * mertensDiff N s) := rfl

theorem continuous_mertensDiff {N : ℕ} (hN : 1 ≤ N) : Continuous (mertensDiff N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold mertensDiff
  exact ((continuous_add_right 1).const_cpow (Or.inl (ofReal_ne_zero.mpr (by positivity)))).sub
    ((continuous_add_right 1).const_cpow (Or.inl (ofReal_ne_zero.mpr hN0.ne')))

theorem differentiable_mertensDiff {N : ℕ} (hN : 1 ≤ N) : Differentiable ℂ (mertensDiff N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  intro s
  unfold mertensDiff
  exact ((differentiableAt_id.add_const 1).const_cpow (Or.inl (ofReal_ne_zero.mpr (by positivity)))).sub
    ((differentiableAt_id.add_const 1).const_cpow (Or.inl (ofReal_ne_zero.mpr hN0.ne')))

theorem regularized_zero : regularized 0 = 1 / 2 := by
  rw [SelbergZeros.Zeta.regularized_eq zero_ne_one, riemannZeta_zero]; norm_num

theorem regularized_ne_zero_iff {s : ℂ} : regularized s = 0 ↔ s ≠ 1 ∧ riemannZeta s = 0 := by
  by_cases hs : s = 1
  · subst hs; simp [regularized]
  · rw [SelbergZeros.Zeta.regularized_eq hs, mul_eq_zero, sub_eq_zero]; tauto

theorem differentiableAt_mertensIntegrand {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs0 : s ≠ 0) (hsm : s ≠ -1)
    (hr : regularized s ≠ 0) : DifferentiableAt ℂ (mertensIntegrand N) s := by
  have hs1 : s + 1 ≠ 0 := fun h => hsm (eq_neg_of_add_eq_zero_left h)
  have hrec : DifferentiableAt ℂ recip s := (differentiableAt_id.sub_const 1).div (SelbergZeros.Zeta.entire s) hr
  have hκ : DifferentiableAt ℂ κ s :=
    (differentiableAt_id.mul (differentiableAt_id.add_const 1)).inv (mul_ne_zero hs0 hs1)
  exact hrec.mul (hκ.mul (differentiable_mertensDiff hN s))

/-- **The residue at `0` is `1/ζ(0) = −2`.** -/
theorem mertensIntegrand_residue_zero {N : ℕ} (hN : 1 ≤ N) :
    Tendsto (fun z => mertensIntegrand N z * (z - 0)) (𝓝[≠] 0) (𝓝 (-2)) := by
  have hrc : ContinuousAt recip 0 :=
    ((continuous_id.sub continuous_const).continuousAt).div (SelbergZeros.Zeta.entire.continuous.continuousAt)
      (by rw [regularized_zero]; norm_num)
  have hc : ContinuousAt (fun z : ℂ => recip z * (mertensDiff N z / (z + 1))) 0 :=
    hrc.mul ((continuous_mertensDiff hN).continuousAt.div (continuous_id.add continuous_const).continuousAt
      (by norm_num))
  have hv : recip 0 * (mertensDiff N 0 / (0 + 1)) = -2 := by
    simp only [recip, regularized_zero, mertensDiff, zero_add, cpow_one]
    push_cast; norm_num
  have ht := hc.tendsto
  rw [hv] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [mertensIntegrand_eq, κ, sub_zero]
  have hz0 : z ≠ 0 := hz
  by_cases hz1 : z + 1 = 0
  · simp [hz1]
  · field_simp

/-- **The residue at a simple zero `ρ` is `κ(ρ)((N+1)^{ρ+1} − N^{ρ+1})/ζ′(ρ)`.** -/
theorem mertensIntegrand_residue_rho {N : ℕ} (hN : 1 ≤ N) {ρ : ℂ} (hρ : riemannZeta ρ = 0) (hρ1 : ρ ≠ 1)
    (hρ0 : ρ ≠ 0) (hρm : ρ ≠ -1) (hd : deriv riemannZeta ρ ≠ 0) :
    Tendsto (fun z => mertensIntegrand N z * (z - ρ)) (𝓝[≠] ρ)
      (𝓝 (κ ρ * mertensDiff N ρ / deriv riemannZeta ρ)) := by
  have hρ1' : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ1
  have hreg : HasDerivAt regularized ((ρ - 1) * deriv riemannZeta ρ) ρ := by
    have h1 : HasDerivAt (fun s : ℂ => (s - 1) * riemannZeta s)
        (1 * riemannZeta ρ + (ρ - 1) * deriv riemannZeta ρ) ρ :=
      ((hasDerivAt_id ρ).sub_const 1).mul (differentiableAt_riemannZeta hρ1).hasDerivAt
    rw [hρ, mul_zero, zero_add] at h1
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hρ1] with s hs
    exact SelbergZeros.Zeta.regularized_eq hs
  have hr0 : regularized ρ = 0 := by rw [SelbergZeros.Zeta.regularized_eq hρ1, hρ, mul_zero]
  set D := (ρ - 1) * deriv riemannZeta ρ with hD
  have hD0 : D ≠ 0 := mul_ne_zero hρ1' hd
  have hslope : Tendsto (slope regularized ρ) (𝓝[≠] ρ) (𝓝 D) := hreg.tendsto_slope
  have hs1 : ρ + 1 ≠ 0 := fun h => hρm (eq_neg_of_add_eq_zero_left h)
  have hκc : ContinuousAt κ ρ :=
    ((continuous_id.mul (continuous_id.add continuous_const)).continuousAt).inv₀ (mul_ne_zero hρ0 hs1)
  have hcont : ContinuousAt (fun z : ℂ => (z - 1) * (κ z * mertensDiff N z)) ρ :=
    (continuous_id.sub continuous_const).continuousAt.mul (hκc.mul (continuous_mertensDiff hN).continuousAt)
  have h := (hcont.tendsto.mono_left nhdsWithin_le_nhds).div hslope hD0
  have hv : (ρ - 1) * (κ ρ * mertensDiff N ρ) / D = κ ρ * mertensDiff N ρ / deriv riemannZeta ρ := by
    rw [hD]; field_simp
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzρ : z - ρ ≠ 0 := sub_ne_zero.mpr hz
  rw [Pi.div_apply, slope_def_field, hr0, sub_zero, mertensIntegrand_eq, recip]
  by_cases hrz : regularized z = 0
  · simp [hrz]
  · field_simp

/-- The zeros counted: `ρ` with `0 < Re ρ < 1`, `−T < Im ρ ≤ T`. -/
def zerosBelow (T : ℝ) : Finset ℂ := (zerosIn_finite (-T) T).toFinset

theorem mem_zerosBelow {T : ℝ} {ρ : ℂ} :
    ρ ∈ zerosBelow T ↔ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧ -T < ρ.im ∧ ρ.im ≤ T := by
  simp only [zerosBelow, Set.Finite.mem_toFinset, Zeta23.zerosIn, Zeta23.IsNontrivialZero, Set.mem_setOf_eq]
  tauto

/-- Every zero of `ζ` right of `−2` other than the pole is on the line (the tree's `RH.riemann_hypothesis`). -/
theorem re_eq_half_of_zero {s : ℂ} (hs : riemannZeta s = 0) (hre : -2 < s.re) (hs1 : s ≠ 1) : s.re = 1 / 2 := by
  refine RH.riemann_hypothesis s hs ?_ hs1
  rintro ⟨n, rfl⟩
  simp at hre
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

/-- **Mertens' formula on the rectangle `[−½, 2] × [−T, T]`**, `T` the ordinate of no zero, every zero simple. -/
theorem mertens_rect {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 1 ≤ T)
    (hord : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T ∧ ρ.im ≠ -T)
    (hsimple : ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re = 1 / 2 → deriv riemannZeta ρ ≠ 0) :
    boundaryIntegral (mertensIntegrand N) (-1 / 2) 2 (-T) T =
      ∑ ρ ∈ zerosBelow T, κ ρ * mertensDiff N ρ / deriv riemannZeta ρ - 2 := by
  have h0S : (0 : ℂ) ∉ zerosBelow T := fun h => by
    have := (mem_zerosBelow.mp h).2.1; simp at this
  have hSprops : ∀ ρ ∈ zerosBelow T, riemannZeta ρ = 0 ∧ ρ.re = 1 / 2 ∧ -T < ρ.im ∧ ρ.im < T := by
    intro ρ hρ
    obtain ⟨hz, h1, h2, h3, h4⟩ := mem_zerosBelow.mp hρ
    have hρ1 : ρ ≠ 1 := fun h => by rw [h] at h2; simp at h2
    exact ⟨hz, re_eq_half_of_zero hz (by linarith) hρ1, h3, lt_of_le_of_ne h4 (hord ρ hz).1⟩
  set r : ℂ → ℂ := fun p => if p = 0 then -2 else κ p * mertensDiff N p / deriv riemannZeta p with hr
  have hres := residues (f := mertensIntegrand N) (s := insert 0 (zerosBelow T)) (r := r)
    (a := -1 / 2) (b := 2) (c := -T) (d := T)
    (fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simp only [innerRect, mem_reProdIm, Complex.zero_re, Complex.zero_im, mem_Ioo]
        exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩⟩
      · obtain ⟨_, hre, h3, h4⟩ := hSprops p hp
        simp only [innerRect, mem_reProdIm, mem_Ioo, hre]
        exact ⟨⟨by norm_num, by norm_num⟩, ⟨h3, h4⟩⟩)
    (by
      intro s hs
      have hsrect := hs.1
      have hsnot : s ∉ insert (0 : ℂ) (zerosBelow T) := hs.2
      have hs0 : s ≠ 0 := fun h => hsnot (h ▸ Finset.mem_insert_self _ _)
      have hsS : s ∉ zerosBelow T := fun h => hsnot (Finset.mem_insert_of_mem h)
      obtain ⟨hre, him⟩ := mem_reProdIm.mp hsrect
      rw [Set.uIcc_of_le (by norm_num)] at hre
      rw [Set.uIcc_of_le (by linarith)] at him
      have hsm : s ≠ -1 := fun h => by rw [h] at hre; norm_num at hre
      have hr0 : regularized s ≠ 0 := by
        intro h0
        obtain ⟨hs1, hz⟩ := regularized_ne_zero_iff.mp h0
        have hhalf := re_eq_half_of_zero hz (by linarith [hre.1]) hs1
        refine hsS (mem_zerosBelow.mpr ⟨hz, by rw [hhalf]; norm_num, by rw [hhalf]; norm_num,
          lt_of_le_of_ne him.1 (fun h => (hord s hz).2 h.symm), him.2⟩)
      exact (differentiableAt_mertensIntegrand hN hs0 hsm hr0).differentiableWithinAt)
    (by
      intro p hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · simp only [hr, if_pos rfl]; exact mertensIntegrand_residue_zero hN
      · have hp0 : p ≠ 0 := fun h => h0S (h ▸ hp)
        obtain ⟨hz, hre, _, _⟩ := hSprops p hp
        simp only [hr, if_neg hp0]
        refine mertensIntegrand_residue_rho hN hz (fun h => by rw [h] at hre; norm_num at hre) hp0
          (fun h => by rw [h] at hre; norm_num at hre) (hsimple p hz hre))
  rw [hres, Finset.sum_insert h0S]
  simp only [hr, if_pos rfl]
  rw [add_comm, ← sub_eq_add_neg]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : p ≠ 0 := fun h => h0S (h ▸ hp)
  simp [hp0]

/-! ### The edges -/

theorem norm_inv_zeta_conj (s : ℂ) : ‖(riemannZeta ((starRingEnd ℂ) s))⁻¹‖ = ‖(riemannZeta s)⁻¹‖ := by
  rw [RH.Thesis.Xi.riemannZeta_conj_vendored, ← map_inv₀, Complex.norm_conj]

/-- **Good heights on the whole strip `−½ ≤ σ ≤ 2`, at `T` and at `−T`**: `inv_zeta_good_heights` at `ε = ½`, reflected by
`inv_zeta_reflect` left of the line and by conjugation below the axis. -/
theorem inv_zeta_good_heights_strip : ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ → ℝ, (∀ j : ℕ, (j : ℝ) + 8 ≤ T j ∧ T j ≤ j + 9) ∧
    (∀ j, ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.im ≠ T j ∧ ρ.im ≠ -T j) ∧
    ∀ j, ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 2 →
      ‖(riemannZeta (σ + T j * I))⁻¹‖ ≤ C * (T j + 6) ^ (1 / 2 : ℝ) ∧
      ‖(riemannZeta (σ - T j * I))⁻¹‖ ≤ C * (T j + 6) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC, hgh⟩ := inv_zeta_good_heights (ε := 1 / 2) (by norm_num)
  obtain ⟨CR, hCR, hR⟩ := inv_zeta_reflect
  choose! Tf hT1 hT2 hord hbd using hgh
  refine ⟨C * (CR + 1), by positivity, fun j => Tf (j + 8), fun j => ?_, fun j ρ hρ => ?_,
    fun j σ h1 h2 => ?_⟩
  · have a := hT1 (j + 8) (by omega)
    have b := hT2 (j + 8) (by omega)
    push_cast at a b
    constructor <;> linarith
  · refine ⟨hord (j + 8) (by omega) ρ hρ, fun h => ?_⟩
    have hc : riemannZeta ((starRingEnd ℂ) ρ) = 0 := by
      rw [RH.Thesis.Xi.riemannZeta_conj_vendored, hρ, map_zero]
    exact hord (j + 8) (by omega) _ hc (by rw [Complex.conj_im, h, neg_neg])
  · set T := Tf (j + 8) with hTdef
    have hT8 : 8 ≤ T := by
      have := hT1 (j + 8) (by omega); push_cast at this; linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    have hb : ∀ σ' : ℝ, 1 / 2 ≤ σ' → σ' ≤ 2 → ‖(riemannZeta (σ' + T * I))⁻¹‖ ≤ C * (T + 6) ^ (1 / 2 : ℝ) :=
      hbd (j + 8) (by omega)
    have hpow : 0 ≤ C * (T + 6) ^ (1 / 2 : ℝ) := by positivity
    have hplus : ∀ σ' : ℝ, -1 / 2 ≤ σ' → σ' ≤ 2 →
        ‖(riemannZeta (σ' + T * I))⁻¹‖ ≤ C * (CR + 1) * (T + 6) ^ (1 / 2 : ℝ) := by
      intro σ' h1 h2
      rcases le_or_gt (1 / 2) σ' with h | h
      · calc ‖(riemannZeta (σ' + T * I))⁻¹‖ ≤ C * (T + 6) ^ (1 / 2 : ℝ) := hb σ' h h2
          _ ≤ C * (CR + 1) * (T + 6) ^ (1 / 2 : ℝ) := by nlinarith
      · have hr := hR ((σ' : ℂ) + T * I) (by simpa using h1) (by simp; linarith)
          (by simp; rw [abs_of_nonneg (by linarith)]; linarith)
        have e : 1 - ((σ' : ℂ) + T * I) = (starRingEnd ℂ) (((1 - σ' : ℝ) : ℂ) + T * I) := by
          apply Complex.ext <;> simp
        rw [e, norm_inv_zeta_conj] at hr
        have h3 := hb (1 - σ') (by linarith) (by linarith)
        calc ‖(riemannZeta (σ' + T * I))⁻¹‖ ≤ CR * ‖(riemannZeta (((1 - σ' : ℝ) : ℂ) + T * I))⁻¹‖ := hr
          _ ≤ CR * (C * (T + 6) ^ (1 / 2 : ℝ)) := by gcongr
          _ ≤ C * (CR + 1) * (T + 6) ^ (1 / 2 : ℝ) := by nlinarith
    refine ⟨hplus σ h1 h2, ?_⟩
    have hconj : (σ : ℂ) - T * I = (starRingEnd ℂ) ((σ : ℂ) + T * I) := by
      apply Complex.ext <;> simp
    rw [hconj, norm_inv_zeta_conj]
    exact hplus σ h1 h2

theorem avg_eq_div (f : ℝ → ℂ) : avg f = (∫ t, f t) / (2 * Real.pi) := by
  simp only [avg, Complex.real_smul]
  push_cast
  ring

/-- `t ↦ ζ⁻¹ κ ((N+1)^{s+1} − N^{s+1})` on `Re s = 2` is integrable (`RH.PrimeErrors.recip_factor_int`). -/
theorem integrable_mertensIntegrand_two {N : ℕ} (hN : 1 ≤ N) :
    Integrable fun t : ℝ => mertensIntegrand N (line 2 t) := by
  have h := RH.PrimeErrors.zeroFree_of_rh RH.riemann_hypothesis
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N + 1 : ℝ) := by linarith
  have h1 := (RH.PrimeErrors.recip_factor_int h hN1).const_mul (((N + 1 : ℝ) : ℂ))
  have h2 := (RH.PrimeErrors.recip_factor_int h hN0).const_mul (((N : ℝ) : ℂ))
  refine (h1.sub h2).congr (Eventually.of_forall fun t => ?_)
  simp only [Pi.sub_apply, mertensIntegrand_eq, mertensDiff, factor]
  rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr hN1.ne'), Complex.cpow_add _ _ (ofReal_ne_zero.mpr hN0.ne'),
    Complex.cpow_one, Complex.cpow_one]
  ring

/-- **The right edge tends to `M(N)`**: `RH.PrimeErrors.mertens_perron`. -/
theorem tendsto_right_edge {N : ℕ} (hN : 1 ≤ N) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun j => verticalEdge (mertensIntegrand N) 2 (-T j) (T j)) atTop
      (𝓝 ((RH.Thesis.MoebiusDoor.mertens (N : ℝ) : ℤ) : ℂ)) := by
  rw [RH.PrimeErrors.mertens_perron (RH.PrimeErrors.zeroFree_of_rh RH.riemann_hypothesis) hN, avg_eq_div]
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral (integrable_mertensIntegrand_two hN)
    (tendsto_neg_atTop_atBot.comp hT) hT
  exact hlim.div_const _

theorem zeta_ne_zero_left_line (t : ℝ) : riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * I) ≠ 0 := by
  intro h
  have hre := re_eq_half_of_zero h (by simp; norm_num)
    (fun h1 => by have := congrArg Complex.re h1; simp at this; norm_num at this)
  simp at hre
  norm_num at hre

/-- **`1/ζ` on `Re s = −½`**: `‖ζ(−½ + it)⁻¹‖ ≤ C (1 + |t|)^{1/2}`. -/
theorem inv_zeta_left_line : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
    ‖(riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * I))⁻¹‖ ≤ C * (1 + |t|) ^ (1 / 2 : ℝ) := by
  obtain ⟨CR, hCR, hR⟩ := inv_zeta_reflect
  obtain ⟨CI, hCI, hI⟩ := RH.PrimeErrors.inv_zeta_bound (δ := 1) (ε := 1 / 2) one_pos le_rfl (by norm_num)
  have hcont : Continuous fun t : ℝ => (riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * I))⁻¹ := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hne1 : ((-1 / 2 : ℝ) : ℂ) + t * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; norm_num at this
    have h1 : ContinuousAt riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * I) :=
      (differentiableAt_riemannZeta hne1).continuousAt
    have h2 : Continuous fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + t * I := by fun_prop
    exact (ContinuousAt.comp (f := fun t : ℝ => ((-1 / 2 : ℝ) : ℂ) + t * I) (x := t) h1
      h2.continuousAt).inv₀ (zeta_ne_zero_left_line t)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max (max B 1) (CR * CI), by positivity, fun t => ?_⟩
  have hp : 1 ≤ (1 + |t|) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  have hM : 0 < max (max B 1) (CR * CI) := by positivity
  rcases le_or_gt |t| 1 with ht | ht
  · have hmem : t ∈ Icc (-1 : ℝ) 1 := ⟨(abs_le.mp ht).1, (abs_le.mp ht).2⟩
    have := hB t hmem
    calc ‖(riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * I))⁻¹‖ ≤ B := this
      _ ≤ max (max B 1) (CR * CI) := (le_max_left _ _).trans (le_max_left _ _)
      _ ≤ max (max B 1) (CR * CI) * (1 + |t|) ^ (1 / 2 : ℝ) := le_mul_of_one_le_right hM.le hp
  · have hr := hR (((-1 / 2 : ℝ) : ℂ) + t * I) (by simp) (by simp; norm_num) (by simp; exact ht.le)
    have hs : (1 : ℂ) - (((-1 / 2 : ℝ) : ℂ) + t * I) = ((3 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hs] at hr
    have hi := hI (((3 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I) (by simp; norm_num) (by simp; norm_num)
      (fun h => by have := congrArg Complex.re h; simp at this; norm_num at this)
    have him : (((3 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I).im = -t := by simp
    rw [him, abs_neg] at hi
    calc ‖(riemannZeta (((-1 / 2 : ℝ) : ℂ) + t * I))⁻¹‖
        ≤ CR * ‖(riemannZeta (((3 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I))⁻¹‖ := hr
      _ ≤ CR * (CI * (1 + |t|) ^ (1 / 2 : ℝ)) := by gcongr
      _ = CR * CI * (1 + |t|) ^ (1 / 2 : ℝ) := by ring
      _ ≤ max (max B 1) (CR * CI) * (1 + |t|) ^ (1 / 2 : ℝ) := by gcongr; exact le_max_right _ _

/-- On `Re s = −½` the integrand is `O((1 + |t|)^{−3/2})`, so integrable. -/
theorem integrable_mertensIntegrand_left {N : ℕ} (hN : 1 ≤ N) :
    Integrable fun t : ℝ => mertensIntegrand N (line (-1 / 2) t) := by
  obtain ⟨C, hC, hb⟩ := inv_zeta_left_line
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N + 1 : ℝ) := by linarith
  have hc : Continuous fun t : ℝ => mertensIntegrand N (line (-1 / 2) t) := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hs0 : line (-1 / 2) t ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp [line] at this
    have hsm : line (-1 / 2) t ≠ -1 := fun h => by
      have := congrArg Complex.re h; simp [line] at this; norm_num at this
    have hr : regularized (line (-1 / 2) t) ≠ 0 := fun h =>
      (zeta_ne_zero_left_line t) (regularized_ne_zero_iff.mp h).2
    exact (differentiableAt_mertensIntegrand hN hs0 hsm hr).continuousAt.comp
      (SelbergZeros.Perron.line_cont _).continuousAt
  refine ((SelbergZeros.Perron.height_int (by norm_num : (1 : ℝ) < 3 / 2)).const_mul
    (C * 18 * (N + 1 : ℝ) ^ (1 / 2 : ℝ))).mono' hc.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  set s := line (-1 / 2) t with hsdef
  have hre : s.re = -1 / 2 := by simp [hsdef, line]
  have him : s.im = t := by simp [hsdef, line]
  have hs1 : s ≠ 1 := fun h => by rw [h] at hre; norm_num at hre
  have hp := SelbergZeros.Zeta.height_pos t
  have hn1 : height t ≤ 3 * ‖s‖ := by
    have a := Complex.abs_im_le_norm s
    have b := Complex.abs_re_le_norm s
    rw [hre] at b; rw [him] at a
    unfold height; norm_num at b; linarith
  have hn2 : height t ≤ 3 * ‖s + 1‖ := by
    have a := Complex.abs_im_le_norm (s + 1)
    have b := Complex.abs_re_le_norm (s + 1)
    rw [add_re, one_re, hre] at b; rw [add_im, one_im, add_zero, him] at a
    unfold height; norm_num at b; linarith
  have hκ : ‖κ s‖ ≤ 9 * height t ^ (-(2 : ℝ)) := by
    rw [κ, norm_inv, norm_mul, Real.rpow_neg hp.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by
        have : 0 < ‖s‖ := by linarith
        have : 0 < ‖s + 1‖ := by linarith
        positivity)]
    nlinarith [mul_le_mul hn1 hn2 hp.le (by positivity)]
  have hD : ‖mertensDiff N s‖ ≤ 2 * (N + 1 : ℝ) ^ (1 / 2 : ℝ) := by
    unfold mertensDiff
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hN1, Complex.norm_cpow_eq_rpow_re_of_pos hN0, add_re, one_re, hre]
    have : (N : ℝ) ^ (-1 / 2 + 1 : ℝ) ≤ (N + 1 : ℝ) ^ (-1 / 2 + 1 : ℝ) :=
      Real.rpow_le_rpow hN0.le (by linarith) (by norm_num)
    norm_num at this ⊢
    linarith
  have hz := hb t
  rw [show (((-1 / 2 : ℝ) : ℂ) + t * I) = s by simp [hsdef, line]] at hz
  rw [mertensIntegrand_eq, norm_mul, norm_mul, recip_eq hs1]
  calc ‖(riemannZeta s)⁻¹‖ * (‖κ s‖ * ‖mertensDiff N s‖)
      ≤ (C * height t ^ (1 / 2 : ℝ)) * (9 * height t ^ (-(2 : ℝ)) * (2 * (N + 1 : ℝ) ^ (1 / 2 : ℝ))) := by
        gcongr
        exact hz
    _ = C * 18 * (N + 1 : ℝ) ^ (1 / 2 : ℝ) * (height t ^ (1 / 2 : ℝ) * height t ^ (-(2 : ℝ))) := by ring
    _ = C * 18 * (N + 1 : ℝ) ^ (1 / 2 : ℝ) * height t ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_add hp]; norm_num

/-- **The left edge converges**, to `L(N) = (1/2π) ∫ ζ⁻¹ κ ((N+1)^{s+1} − N^{s+1})` on `Re s = −½`. -/
theorem tendsto_left_edge {N : ℕ} (hN : 1 ≤ N) {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun j => verticalEdge (mertensIntegrand N) (-1 / 2) (-T j) (T j)) atTop
      (𝓝 (avg fun t => mertensIntegrand N (line (-1 / 2) t))) := by
  rw [avg_eq_div]
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral (integrable_mertensIntegrand_left hN)
    (tendsto_neg_atTop_atBot.comp hT) hT
  exact hlim.div_const _

/-- **The horizontal edges vanish at the good heights**, like `1/T`. -/
theorem tendsto_horizontal {N : ℕ} (hN : 1 ≤ N) {C : ℝ} (hC : 0 < C) {T : ℕ → ℝ}
    (hT8 : ∀ j, (8 : ℝ) ≤ T j) (hTtop : Tendsto T atTop atTop)
    (hb : ∀ j, ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 2 →
      ‖(riemannZeta (σ + T j * I))⁻¹‖ ≤ C * (T j + 6) ^ (1 / 2 : ℝ) ∧
      ‖(riemannZeta (σ - T j * I))⁻¹‖ ≤ C * (T j + 6) ^ (1 / 2 : ℝ)) :
    Tendsto (fun j => horizontalEdge (mertensIntegrand N) (-T j) (-1 / 2) 2 -
      horizontalEdge (mertensIntegrand N) (T j) (-1 / 2) 2) atTop (𝓝 0) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (0 : ℝ) < (N + 1 : ℝ) := by linarith
  set K : ℝ := 4 * C * (N + 1 : ℝ) ^ (3 : ℝ) with hK
  -- the integrand on the two horizontals
  have hpt : ∀ j, ∀ y : ℝ, (y = T j ∨ y = -T j) → ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 2 →
      ‖mertensIntegrand N (xy σ y)‖ ≤ K / T j := by
    intro j y hy σ h1 h2
    have hTj := hT8 j
    set s := xy σ y with hsdef
    have hre : s.re = σ := by simp [hsdef]
    have him : |s.im| = T j := by rcases hy with rfl | rfl <;> simp [hsdef] <;> linarith
    have hs1 : s ≠ 1 := fun h => by
      have := congrArg Complex.im h; rw [h] at him; simp at him; linarith
    have hz : ‖(riemannZeta s)⁻¹‖ ≤ C * (T j + 6) ^ (1 / 2 : ℝ) := by
      rcases hy with rfl | rfl
      · have := (hb j σ h1 h2).1; simpa [hsdef, xy] using this
      · have := (hb j σ h1 h2).2
        rw [show (σ : ℂ) - T j * I = xy σ (-T j) by simp [xy]; ring] at this
        exact this
    have hns : T j ≤ ‖s‖ := him ▸ Complex.abs_im_le_norm s
    have hns1 : T j ≤ ‖s + 1‖ := by
      have := Complex.abs_im_le_norm (s + 1); rw [add_im, one_im, add_zero, him] at this; exact this
    have hκ : ‖κ s‖ ≤ (T j ^ 2)⁻¹ := by
      rw [κ, norm_inv, norm_mul]
      exact inv_anti₀ (by positivity) (by nlinarith)
    have hD : ‖mertensDiff N s‖ ≤ 2 * (N + 1 : ℝ) ^ (3 : ℝ) := by
      unfold mertensDiff
      refine (norm_sub_le _ _).trans ?_
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hN1, Complex.norm_cpow_eq_rpow_re_of_pos hN0, add_re, one_re, hre]
      have e1 : (N + 1 : ℝ) ^ (σ + 1) ≤ (N + 1 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have e2 : (N : ℝ) ^ (σ + 1) ≤ (N + 1 : ℝ) ^ (σ + 1) := Real.rpow_le_rpow hN0.le (by linarith) (by linarith)
      linarith
    have hsq : (T j + 6) ^ (1 / 2 : ℝ) ≤ 2 * T j := by
      calc (T j + 6) ^ (1 / 2 : ℝ) ≤ (T j + 6) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ ≤ 2 * T j := by rw [Real.rpow_one]; linarith
    rw [mertensIntegrand_eq, norm_mul, norm_mul, recip_eq hs1]
    calc ‖(riemannZeta s)⁻¹‖ * (‖κ s‖ * ‖mertensDiff N s‖)
        ≤ (C * (2 * T j)) * ((T j ^ 2)⁻¹ * (2 * (N + 1 : ℝ) ^ (3 : ℝ))) := by
          gcongr
          exact hz.trans (by gcongr)
      _ = K / T j := by rw [hK]; field_simp; ring
  have hedge : ∀ j, ∀ y : ℝ, (y = T j ∨ y = -T j) →
      ‖horizontalEdge (mertensIntegrand N) y (-1 / 2) 2‖ ≤ K / T j := by
    intro j y hy
    have hTj := hT8 j
    unfold horizontalEdge
    rw [norm_div]
    have hint : ‖∫ t in (-1 / 2 : ℝ)..2, mertensIntegrand N (xy t y)‖ ≤ K / T j * |2 - (-1 / 2)| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
        rw [Set.uIoc_of_le (by norm_num)] at ht
        exact hpt j y hy t ht.1.le ht.2
    have h2pi : ‖(2 * (Real.pi : ℂ) * I)‖ = 2 * Real.pi := by
      rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]; norm_num
    rw [h2pi, div_le_iff₀ (by positivity)]
    have hK0 : 0 ≤ K / T j := by rw [hK]; positivity
    have := Real.pi_gt_three
    norm_num at hint
    nlinarith
  have hbound : ∀ j, ‖horizontalEdge (mertensIntegrand N) (-T j) (-1 / 2) 2 -
      horizontalEdge (mertensIntegrand N) (T j) (-1 / 2) 2‖ ≤ 2 * (K / T j) := by
    intro j
    refine (norm_sub_le _ _).trans ?_
    have a := hedge j (-T j) (Or.inr rfl)
    have b := hedge j (T j) (Or.inl rfl)
    linarith
  have hlim : Tendsto (fun j => 2 * (K / T j)) atTop (𝓝 0) := by
    have := ((tendsto_inv_atTop_zero.comp hTtop).const_mul K).const_mul 2
    simpa [div_eq_mul_inv] using this
  exact squeeze_zero_norm hbound hlim

/-- Every zero on the line is simple: the named hypothesis. -/
def AllZerosSimple : Prop := ∀ ρ : ℂ, riemannZeta ρ = 0 → ρ.re = 1 / 2 → deriv riemannZeta ρ ≠ 0

/-- **Mertens' explicit formula, Riesz form.** If every zero is simple, there are heights `T_j ∈ [j + 8, j + 9]` such that
for every `N ≥ 1`, `∑_{|γ| < T_j} κ(ρ)((N+1)^{ρ+1} − N^{ρ+1})/ζ′(ρ) → M(N) + 2 − L(N)`. -/
theorem mertens_explicit (hsimple : AllZerosSimple) :
    ∃ T : ℕ → ℝ, (∀ j : ℕ, (j : ℝ) + 8 ≤ T j ∧ T j ≤ j + 9) ∧ ∀ N : ℕ, 1 ≤ N →
      Tendsto (fun j => ∑ ρ ∈ zerosBelow (T j), κ ρ * mertensDiff N ρ / deriv riemannZeta ρ) atTop
        (𝓝 (((RH.Thesis.MoebiusDoor.mertens (N : ℝ) : ℤ) : ℂ) + 2 -
          avg fun t => mertensIntegrand N (line (-1 / 2) t))) := by
  obtain ⟨C, hC, T, hTb, hord, hbd⟩ := inv_zeta_good_heights_strip
  refine ⟨T, hTb, fun N hN => ?_⟩
  have hT8 : ∀ j, (8 : ℝ) ≤ T j := fun j => by linarith [(hTb j).1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  have hTtop : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun j => by linarith [(hTb j).1]) tendsto_natCast_atTop_atTop
  have e : ∀ j, ∑ ρ ∈ zerosBelow (T j), κ ρ * mertensDiff N ρ / deriv riemannZeta ρ =
      verticalEdge (mertensIntegrand N) 2 (-T j) (T j) - verticalEdge (mertensIntegrand N) (-1 / 2) (-T j) (T j) +
        (horizontalEdge (mertensIntegrand N) (-T j) (-1 / 2) 2 -
          horizontalEdge (mertensIntegrand N) (T j) (-1 / 2) 2) + 2 := by
    intro j
    have h := mertens_rect hN (T := T j) (by linarith [hT8 j]) (hord j) hsimple
    unfold boundaryIntegral at h
    linear_combination -h
  simp_rw [e]
  have hlim := (((tendsto_right_edge hN hTtop).sub (tendsto_left_edge hN hTtop)).add
    (tendsto_horizontal hN hC hT8 hTtop hbd)).add_const (2 : ℂ)
  convert hlim using 2
  ring

end

end RH.ZetaDirac
