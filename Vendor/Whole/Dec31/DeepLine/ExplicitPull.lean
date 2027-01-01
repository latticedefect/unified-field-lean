import Vendor.Whole.Dec31.DeepLine.Zeros
import Vendor.Whole.Dec31.DeepLine.Quarter

/-!
# DeepLine.ExplicitPull: `ψ₀(χ, u) = O(√u log² u)` from the explicit formula and GRH

The truncated explicit formula with the contour at `Re s = ¼` (`RH.DeepLine.ExplicitFormulaQuarter`, Alpöge's
`explicit_formula_closed` with the error `C (u log²(quT)/T + u^{1/4} log²(quT))`; proved, `RH.DeepLine.explicitFormulaQuarter`;
the hypothesis `hE` of the `_of_quarter` forms): `ψ₀(χ, u)` plus the sum of `u^ρ/ρ` over the zeros up to height `T` is at most
`C (u log²(quT)/T + log(qu) + Σ_{|γ| ≤ 1} 1/|ρ|)`. The reciprocal sum `Σ_{|γ| ≤ T} 1/|ρ|` is bounded by
`RH.DeepLine.recip_bound` (`DeepLine.Zeros`).

With GRH for `χ` (every zero of the strip on `Re ρ = ½`; a theorem of the tree for every primitive `χ`,
`RH.DeepLine.grhChi`) the zero sum is at most `√u Σ 1/|ρ|`, so `ψ₀(χ, u) = O(√u log² u)` (`psi_grh_bound`, and with GRH
discharged `psi_bound`). Deep RH for `χ` needs `ψ₀(χ, u) = o(√u log u)` (Conrad's form of the first-order clock sum). GRH
gives one `log u` less than that.
-/

set_option autoImplicit false

namespace RH.DeepLine.ExplicitPull

open GlobalTheory.Mem.An

theorem norm_zsum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T : ℝ) (f : ℂ → ℂ) :
    ‖zsum χ t T f‖ ≤ zsumR χ t T (fun ρ => ‖f ρ‖) := by
  have hf := RH.DeepLine.zfin χ t T
  unfold zsum
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, RH.DeepLine.zsumR_eq]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun ρ _ => ?_))
  rw [norm_mul, Complex.norm_natCast]

theorem zsumR_mul_const {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T c : ℝ) (f : ℂ → ℝ) :
    zsumR χ t T (fun ρ => c * f ρ) = c * zsumR χ t T f := by
  rw [RH.DeepLine.zsumR_eq, RH.DeepLine.zsumR_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ => by ring

theorem zsumR_congr {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t T : ℝ) {f g : ℂ → ℝ}
    (h : ∀ ρ ∈ zerosIn χ t T, f ρ = g ρ) : zsumR χ t T f = zsumR χ t T g := by
  rw [RH.DeepLine.zsumR_eq, RH.DeepLine.zsumR_eq]
  refine Finset.sum_congr rfl fun ρ hρ => ?_
  rw [h ρ ((RH.DeepLine.zfin χ t T).mem_toFinset.1 hρ)]

/-- **The zero sum under GRH**: `|Σ_{|γ| ≤ T} u^ρ/ρ| ≤ √u Σ_{|γ| ≤ T} 1/|ρ|`. -/
theorem norm_zsum_grh {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hG : GRHChi χ) (u T : ℝ) (hu : 0 < u) :
    ‖zsum χ 0 T (fun ρ => (u : ℂ) ^ ρ / ρ)‖ ≤ Real.sqrt u * zsumR χ 0 T (fun ρ => 1 / ‖ρ‖) := by
  refine (norm_zsum_le χ 0 T _).trans (le_of_eq ?_)
  rw [← zsumR_mul_const]
  refine zsumR_congr χ 0 T fun ρ hρ => ?_
  obtain ⟨h0, h1, _, hz⟩ := hρ
  have hre := hG ρ h0 h1 hz
  rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hu, hre, Real.sqrt_eq_rpow]
  ring

/-- **GRH gives `ψ₀(χ, u) = O(√u log² u)`**: for every primitive `χ` mod `q` satisfying GRH and every `u ≥ 2`,
`|ψ₀(χ, u)| ≤ C (√u (q² log²(3q) + log²(qu)) + log²(qu²) + log(qu) + q² log²(3q))`, from the explicit formula with the contour at `Re s = ¼` (`hE`; its `u^{1/4} log²(qu²)` is at most
`4 √u log²(qu)`)
at height `T = u` and its bound on `Σ 1/|ρ|`. On the deep RH route: the bound GRH gives, one `log u` above deep RH's
`PsiLittleO`. -/
theorem psi_grh_bound (hE : ExplicitFormulaQuarter) : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → GRHChi χ →
    ∀ u : ℝ, 2 ≤ u → ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u‖ ≤
      C * (Real.sqrt u * ((q : ℝ) ^ 2 * Real.log (3 * q) ^ 2 + Real.log (q * u) ^ 2) + Real.log (q * u * u) ^ 2 +
        Real.log (q * u) + (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2) := by
  obtain ⟨C₁, h₁⟩ := hE
  obtain ⟨C₂, hC₂, h₂⟩ := RH.DeepLine.recip_bound
  refine ⟨5 * |C₁| + C₂ + 1, fun q _ χ hχ hG u hu => ?_⟩
  have hu0 : 0 < u := by linarith
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  obtain ⟨-, rT⟩ := h₂ q χ hχ u hu
  have e := h₁ q χ hχ u u hu le_rfl
  have hz := norm_zsum_grh χ hG u u hu0
  have hdiv : u * Real.log (q * u * u) ^ 2 / u = Real.log (q * u * u) ^ 2 := by field_simp
  rw [hdiv] at e
  have hq1 : (1 : ℝ) ≤ q * u := by nlinarith
  have hlB0 : 0 ≤ Real.log (q * u) := Real.log_nonneg hq1
  have hlogA : Real.log (q * u * u) ≤ 2 * Real.log (q * u) := by
    have h1 : Real.log (q * u * u) = Real.log (q * u) + Real.log u := Real.log_mul (by positivity) hu0.ne'
    have h2 : Real.log u ≤ Real.log (q * u) := Real.log_le_log hu0 (by nlinarith)
    linarith
  have hlA0 : 0 ≤ Real.log (q * u * u) := Real.log_nonneg (by nlinarith)
  have hA4 : Real.log (q * u * u) ^ 2 ≤ 4 * Real.log (q * u) ^ 2 := by nlinarith
  have h14 : u ^ (1 / 4 : ℝ) ≤ Real.sqrt u := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hW : u ^ (1 / 4 : ℝ) * Real.log (q * u * u) ^ 2 ≤ 4 * (Real.sqrt u * Real.log (q * u) ^ 2) := by
    calc u ^ (1 / 4 : ℝ) * Real.log (q * u * u) ^ 2 ≤ Real.sqrt u * (4 * Real.log (q * u) ^ 2) :=
          mul_le_mul h14 hA4 (sq_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hW0 : 0 ≤ u ^ (1 / 4 : ℝ) * Real.log (q * u * u) ^ 2 := by positivity
  generalize Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u = P at e ⊢
  generalize zsum χ 0 u (fun ρ => (u : ℂ) ^ ρ / ρ) = Z at e hz
  generalize zsumR χ 0 u (fun ρ => 1 / ‖ρ‖) = RT at hz rT
  generalize u ^ (1 / 4 : ℝ) * Real.log (q * u * u) ^ 2 = W at e hW hW0
  generalize hA : Real.log (q * u * u) ^ 2 = A at e ⊢
  generalize hL : Real.log (q * u) ^ 2 = L2 at rT hW ⊢
  generalize hB : Real.log (q * u) = B at hlB0 ⊢
  generalize hQ' : (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2 = Q at rT ⊢
  have hA0 : 0 ≤ A := hA ▸ sq_nonneg _
  have hQ : 0 ≤ Q := hQ' ▸ by positivity
  have hL2 : 0 ≤ L2 := hL ▸ sq_nonneg _
  have hs : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
  have hC1 : 0 ≤ |C₁| := abs_nonneg _
  have hPZ : ‖P‖ ≤ ‖P + Z‖ + ‖Z‖ := by
    have := norm_sub_le (P + Z) Z; simpa using this
  have h1 : ‖P + Z‖ ≤ |C₁| * (A + 4 * (Real.sqrt u * L2)) := by
    refine e.trans ?_
    calc C₁ * (A + W) ≤ |C₁| * (A + W) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C₁| * (A + 4 * (Real.sqrt u * L2)) := mul_le_mul_of_nonneg_left (by linarith) hC1
  have h2 : ‖Z‖ ≤ Real.sqrt u * (C₂ * Q + C₂ * L2) := hz.trans (mul_le_mul_of_nonneg_left rT hs)
  calc ‖P‖ ≤ |C₁| * (A + 4 * (Real.sqrt u * L2)) + Real.sqrt u * (C₂ * Q + C₂ * L2) :=
        hPZ.trans (add_le_add h1 h2)
    _ ≤ (5 * |C₁| + C₂ + 1) * (Real.sqrt u * (Q + L2) + A + B + Q) := by
      nlinarith [mul_nonneg hs hQ, mul_nonneg hs hL2, mul_nonneg hC1 hQ, mul_nonneg hC1 hA0, mul_nonneg hC1 hlB0,
        mul_nonneg hC1 (mul_nonneg hs hQ), mul_nonneg hC1 (mul_nonneg hs hL2), mul_nonneg hC₂.le hA0,
        mul_nonneg hC₂.le hlB0, mul_nonneg hC₂.le hQ, mul_nonneg hC₂.le (mul_nonneg hs hQ),
        mul_nonneg hC₂.le (mul_nonneg hs hL2)]

/-- **`ψ₀(χ, u) = O(√u log² u)` for every primitive `χ`**: `psi_grh_bound` with GRH discharged by the tree
(`RH.DeepLine.grhChi`); on the explicit formula `hE`. -/
theorem psi_bound_of_quarter (hE : ExplicitFormulaQuarter) : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ u : ℝ, 2 ≤ u → ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u‖ ≤
      C * (Real.sqrt u * ((q : ℝ) ^ 2 * Real.log (3 * q) ^ 2 + Real.log (q * u) ^ 2) + Real.log (q * u * u) ^ 2 +
        Real.log (q * u) + (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2) := by
  obtain ⟨C, hC⟩ := psi_grh_bound hE
  exact ⟨C, fun q _ χ hχ u hu => hC q χ hχ (grhChi χ hχ) u hu⟩

/-- **`psi_bound`, unconditional**: `psi_bound_of_quarter` on the explicit formula with the contour at `Re s = ¼`
(`RH.DeepLine.explicitFormulaQuarter`). -/
theorem psi_bound : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ.IsPrimitive → ∀ u : ℝ, 2 ≤ u → ‖Formalism.MainNotions.GlobalTheoryTheory.psi0 χ u‖ ≤
      C * (Real.sqrt u * ((q : ℝ) ^ 2 * Real.log (3 * q) ^ 2 + Real.log (q * u) ^ 2) + Real.log (q * u * u) ^ 2 +
        Real.log (q * u) + (q : ℝ) ^ 2 * Real.log (3 * q) ^ 2) := by
  exact psi_bound_of_quarter RH.DeepLine.explicitFormulaQuarter

end RH.DeepLine.ExplicitPull
