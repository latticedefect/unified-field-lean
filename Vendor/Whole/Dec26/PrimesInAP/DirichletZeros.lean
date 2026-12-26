import Vendor.Whole.Dec26.NFExplicit.LogDerivBound
import Vendor.Whole.Dec25.SymSqEntire.Shimura.EisArithLBound
import Vendor.Whole.Dec24.AlpogePortTargets.DirichletGRH

/-!
# The zeros of a Dirichlet `L(s, χ)`, `χ ≠ 1`: density, the left line, good heights (2026-12-26)

Tom: "do primes in progressions from the tree's GRH".

For a nontrivial Dirichlet character `χ` mod `Q`, with `g = L(·, χ)` (Mathlib's `DirichletCharacter.LFunction`, entire,
`L(1, χ) ≠ 0`):
* **`zero_re_L`**: a zero with `Re ρ > 0` has `Re ρ = ½`: the tree's GRH in the strip
  (`RH.AlpogePortTargets.dirichletCriticalLine`) and Mathlib's `LFunction_ne_zero_of_one_le_re`;
* **`disc_data_L`**: Zeta23's Jensen disc `logDeriv_partial_fraction_disk` at `3/2 + it`, `R = 31/20`. Its growth disc,
  of radius `24R/25 = 1.488`, stays in `Re w ≥ 0.012`, where the tree's partial-summation bound
  `‖L(w, χ)‖ ≤ ‖w‖ Q / Re w` holds (`RH.GravityLaw.SymSqEntireProof.Shimura.norm_LFunction_le`); the centre has
  `|L(3/2 + it, χ)| ≥ m > 0` from `L(s, χ) L(s, χμ) = 1` (`L_lower`);
* **`zero_density_L`**, **`logDeriv_left_line_L`** (`|L′/L(¼ + it)| ≤ C log((Q + 1)(|t| + 2))`), **`good_height_L`** (a `T`
  in every `[Y, Y + 1]` with `|L′/L(σ ± iT)| ≤ C log²((Q + 1)(Y + 3))` on `¼ ≤ σ ≤ 2`): as for `ζ_K` in `LogDerivBound`,
  with the disc moved right so that it never leaves `Re w > 0`.

**One constant for every modulus** (Tom: "take what we need and just fill here"): each `C`, and the `m` of `L_lower`, holds
for every `Q` and every `χ ≠ 1` mod `Q` at once. `Q` enters only through `‖L(w, χ)‖ ≤ ‖w‖ Q / Re w` on the growth disc,
as `log Q` (`log_B_le`); `m` needs no `Q`, since `|1/L(3/2 + it, χ)| ≤ Σ n^{−3/2}` for every `χ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.PrimesInAP

open Complex RH.NFExplicit
open scoped LSeries.notation ArithmeticFunction.Moebius

variable {Q : ℕ} [NeZero Q]

theorem order_ne_top_of {g : ℂ → ℂ} (hg : EntireOne g) (z : ℂ) : analyticOrderAt g z ≠ ⊤ := by
  have han : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.1.analyticAt z
  refine han.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ z) ?_
  rw [(hg.1.analyticAt 1).analyticOrderAt_eq_zero.mpr hg.2]
  exact ENat.zero_ne_top

theorem one_le_order_of {g : ℂ → ℂ} (hg : EntireOne g) {ρ : ℂ} (hρ : g ρ = 0) : 1 ≤ analyticOrderNatAt g ρ := by
  by_contra h
  have h0 : analyticOrderNatAt g ρ = 0 := by omega
  have : analyticOrderAt g ρ = 0 := by
    rw [← Nat.cast_analyticOrderNatAt (order_ne_top_of hg ρ), h0]; rfl
  exact ((hg.1.analyticAt ρ).analyticOrderAt_eq_zero.mp this) hρ

/-- `L(s, χ)`, `χ ≠ 1`, is entire with `L(1, χ) ≠ 0`. -/
theorem entireOne_L (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) : EntireOne (DirichletCharacter.LFunction χ) :=
  ⟨DirichletCharacter.differentiable_LFunction hχ, DirichletCharacter.LFunction_apply_one_ne_zero hχ⟩

/-- **GRH for `L(s, χ)` right of `0`**: a zero with `Re ρ > 0` has `Re ρ = ½`. -/
theorem zero_re_L (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) {ρ : ℂ} (hρ0 : 0 < ρ.re)
    (hρ : DirichletCharacter.LFunction χ ρ = 0) : ρ.re = 1 / 2 := by
  by_cases h1 : ρ.re < 1
  · exact RH.AlpogePortTargets.dirichletCriticalLine Q χ ρ hρ0 h1 hρ
  · exact absurd hρ (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (not_lt.mp h1))

/-- **`|L(3/2 + it, χ)| ≥ m > 0`, one `m` for every modulus and character**: `L(s, χ) L(s, χμ) = 1` and
`|L(3/2 + it, χμ)| ≤ Σ n^{−3/2}`. -/
theorem L_lower : ∃ m : ℝ, 0 < m ∧ ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (t : ℝ),
    m ≤ ‖DirichletCharacter.LFunction χ (3 / 2 + t * I)‖ := by
  have hs32 : 1 < ((3 / 2 : ℂ)).re := by norm_num
  have hone : LSeriesSummable 1 (3 / 2 : ℂ) := LSeriesSummable_one_iff.mpr hs32
  set A : ℝ := ∑' n, ‖LSeries.term 1 (3 / 2 : ℂ) n‖ with hA
  have hA1 : 1 ≤ A := by
    have h1 : ‖LSeries.term 1 (3 / 2 : ℂ) 1‖ = 1 := by simp [LSeries.term]
    have := hone.norm.le_tsum 1 (fun j _ => norm_nonneg _)
    rw [h1] at this; exact this
  refine ⟨1 / A, by positivity, fun Q _ χ t => ?_⟩
  have hs : 1 < (3 / 2 + t * I : ℂ).re := by simp; norm_num
  have hle : ∀ n, ‖LSeries.term (↗χ * ↗μ) (3 / 2 + t * I) n‖ ≤ ‖LSeries.term 1 (3 / 2 : ℂ) n‖ := by
    intro n
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    split_ifs with hn
    · exact le_rfl
    · have hre : (3 / 2 + t * I : ℂ).re = ((3 / 2 : ℂ)).re := by simp
      rw [hre]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      simp only [Pi.mul_apply, Pi.one_apply, norm_one, norm_mul]
      have h1 := DirichletCharacter.norm_le_one χ (n : ZMod Q)
      have h2 : ‖((μ n : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      exact mul_le_one₀ h1 (norm_nonneg _) h2
  have hsum : Summable fun n => ‖LSeries.term (↗χ * ↗μ) (3 / 2 + t * I) n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hone.norm
  have hbd : ‖LSeries (↗χ * ↗μ) (3 / 2 + t * I)‖ ≤ A := by
    unfold LSeries
    exact (norm_tsum_le_tsum_norm hsum).trans (hsum.tsum_le_tsum hle hone.norm)
  have h1 := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at h1
  have h2 : ‖DirichletCharacter.LFunction χ (3 / 2 + t * I)‖ * ‖LSeries (↗χ * ↗μ) (3 / 2 + t * I)‖ = 1 := by
    rw [← norm_mul, h1, norm_one]
  have hb := mul_le_mul_of_nonneg_left hbd (norm_nonneg (DirichletCharacter.LFunction χ (3 / 2 + t * I)))
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- `log max(2, A Q (|t| + 6)) ≤ K' log((Q + 1)(|t| + 2))`, one `K'` for all `Q ≥ 1` and `t`. -/
theorem log_B_le {A : ℝ} (hA : 0 ≤ A) : ∃ K' : ℝ, 0 ≤ K' ∧ ∀ (Q t : ℝ), 1 ≤ Q →
    Real.log (max 2 (A * Q * (|t| + 6))) ≤ K' * Real.log ((Q + 1) * (|t| + 2)) := by
  set c := Real.log (3 * (2 + A)) with hc
  have hc0 : 0 ≤ c := Real.log_nonneg (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1 + c / Real.log 2, by positivity, fun Q t hQ => ?_⟩
  have ht : 0 ≤ |t| := abs_nonneg t
  have hX : 2 ≤ (Q + 1) * (|t| + 2) := by nlinarith
  have hL : Real.log 2 ≤ Real.log ((Q + 1) * (|t| + 2)) := Real.log_le_log (by norm_num) hX
  have hmax : max 2 (A * Q * (|t| + 6)) ≤ 3 * (2 + A) * ((Q + 1) * (|t| + 2)) := by
    refine max_le ?_ ?_
    · nlinarith
    · have h1 : A * Q * (|t| + 6) ≤ A * Q * (3 * (|t| + 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 3 * (|t| + 2)) (by positivity : (0 : ℝ) ≤ 2 * Q + 2 + A)]
  calc Real.log (max 2 (A * Q * (|t| + 6))) ≤ Real.log (3 * (2 + A) * ((Q + 1) * (|t| + 2))) :=
        Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) hmax
    _ = c + Real.log ((Q + 1) * (|t| + 2)) := by rw [Real.log_mul (by positivity) (by positivity)]
    _ ≤ (1 + c / Real.log 2) * Real.log ((Q + 1) * (|t| + 2)) := by
        have : c ≤ c / Real.log 2 * Real.log ((Q + 1) * (|t| + 2)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; exact mul_le_mul_of_nonneg_left hL hc0
        nlinarith

/-- **The disc at `3/2 + it`** for `L(s, χ)`, `χ ≠ 1`, radius `R = 31/20`: the zeros `Z` within `22R/25` number
`O(log(|t| + 2))`, and within `83R/100` of the centre `L′/L(s) = Σ_Z m_ρ/(s − ρ) + O(log(|t| + 2))`. -/
theorem disc_data_L : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), χ ≠ 1 → ∀ t : ℝ,
    ∃ Z : Finset ℂ,
    (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0 ∧ ‖ρ - (3 / 2 + t * I)‖ ≤ 22 / 25 * (31 / 20)) ∧
    (∀ ρ : ℂ, DirichletCharacter.LFunction χ ρ = 0 → ‖ρ - (3 / 2 + t * I)‖ ≤ 22 / 25 * (31 / 20) → ρ ∈ Z) ∧
    ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) ≤ C * Real.log ((Q + 1) * (|t| + 2)) ∧
    ∀ s : ℂ, ‖s - (3 / 2 + t * I)‖ ≤ 83 / 100 * (31 / 20) → DirichletCharacter.LFunction χ s ≠ 0 →
      ‖logDeriv (DirichletCharacter.LFunction χ) s -
        ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖ ≤
          C * Real.log ((Q + 1) * (|t| + 2)) := by
  obtain ⟨m, hm0, hm⟩ := L_lower
  set A : ℝ := 250 / 3 / m with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨K', hK'0, hK'⟩ := log_B_le hA0
  set R : ℝ := 31 / 20 with hR
  set κ : ℝ := 1 / Real.log ((24 / 25) / (22 / 25)) with hκ
  have hκ0 : 0 < κ := by
    rw [hκ]; exact one_div_pos.mpr (Real.log_pos (by norm_num))
  refine ⟨(κ + 44795000 / R) * K', by positivity, fun Q _ χ hχ t => ?_⟩
  set g := DirichletCharacter.LFunction χ with hgdef
  set s₀ : ℂ := 3 / 2 + t * I with hs₀
  have hg0 : g s₀ ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hm0 (hm Q χ t))
  have hfB : ∀ w ∈ Metric.closedBall s₀ (24 / 25 * R), ‖g w‖ ≤ max 2 (A * Q * (|t| + 6)) * ‖g s₀‖ := by
    intro w hw
    rw [Metric.mem_closedBall, Complex.dist_eq] at hw
    have hwre : 3 / 250 ≤ w.re := by
      have := Complex.abs_re_le_norm (w - s₀)
      rw [Complex.sub_re] at this
      have hs : s₀.re = 3 / 2 := by simp [hs₀]
      rw [hs] at this
      have := (abs_le.mp (this.trans hw)).1
      norm_num [hR] at this ⊢; linarith
    have hwn : ‖w‖ ≤ |t| + 6 := by
      have h1 : ‖w‖ ≤ ‖s₀‖ + ‖w - s₀‖ := by
        have := norm_add_le s₀ (w - s₀); simpa using this
      have h2 : ‖s₀‖ ≤ 3 / 2 + |t| := by
        rw [hs₀]; refine (norm_add_le _ _).trans ?_
        have e : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by
          rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by norm_num)]
        rw [e, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
      norm_num [hR] at hw; linarith
    have hgw := RH.GravityLaw.SymSqEntireProof.Shimura.norm_LFunction_le χ hχ (s := w) (by linarith)
    have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    have hb1 : ‖g w‖ ≤ (|t| + 6) * Q * (250 / 3) := by
      refine hgw.trans ?_
      rw [div_le_iff₀ (by linarith)]
      have h1 : ‖w‖ * Q ≤ (|t| + 6) * Q := mul_le_mul_of_nonneg_right hwn hQ
      have hk : 0 ≤ (|t| + 6) * Q * (250 / 3) := by positivity
      have h2 := mul_le_mul_of_nonneg_left hwre hk
      have e : (|t| + 6) * Q * (250 / 3) * (3 / 250) = (|t| + 6) * Q := by ring
      linarith
    calc ‖g w‖ ≤ (|t| + 6) * Q * (250 / 3) := hb1
      _ = A * Q * (|t| + 6) * m := by rw [hA]; field_simp
      _ ≤ A * Q * (|t| + 6) * ‖g s₀‖ := mul_le_mul_of_nonneg_left (hm Q χ t) (by positivity)
      _ ≤ max 2 (A * Q * (|t| + 6)) * ‖g s₀‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  obtain ⟨Z, hZ, hcount, herr⟩ := Zeta23.WeilEF.logDeriv_partial_fraction_disk (f := g) (s₀ := s₀) (R := R)
    (B := max 2 (A * Q * (|t| + 6))) (by norm_num [hR]) (fun z _ => (entireOne_L χ hχ).1.analyticAt z) hg0
    (le_max_left _ _) hfB
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  have hlogB := hK' Q t hQ1
  have hL0 : 0 ≤ Real.log ((Q + 1) * (|t| + 2)) := Real.log_nonneg (by nlinarith [abs_nonneg t])
  refine ⟨Z, fun ρ hρ => ?_, fun ρ hρ hd => ?_, ?_, fun s hs hgs => ?_⟩
  · have hmem : ρ ∈ (↑Z : Set ℂ) := hρ
    rw [hZ] at hmem
    refine ⟨hmem.2, ?_⟩
    have := hmem.1
    rw [Metric.mem_closedBall, Complex.dist_eq] at this
    exact this
  · have hmem : ρ ∈ (↑Z : Set ℂ) := by
      rw [hZ]
      refine ⟨?_, hρ⟩
      rw [Metric.mem_closedBall, Complex.dist_eq]
      exact hd
    exact hmem
  · calc ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) ≤ κ * Real.log (max 2 (A * Q * (|t| + 6))) := hcount
      _ ≤ κ * (K' * Real.log ((Q + 1) * (|t| + 2))) := mul_le_mul_of_nonneg_left hlogB hκ0.le
      _ ≤ (κ + 44795000 / R) * K' * Real.log ((Q + 1) * (|t| + 2)) := by
          have : 0 ≤ 44795000 / R * K' * Real.log ((Q + 1) * (|t| + 2)) := by positivity
          nlinarith
  · have hsb : s ∈ Metric.closedBall s₀ (83 / 100 * R) := by
      rw [Metric.mem_closedBall, Complex.dist_eq]; exact hs
    calc _ ≤ 44795000 / R * Real.log (max 2 (A * Q * (|t| + 6))) := herr s hsb hgs
      _ ≤ 44795000 / R * (K' * Real.log ((Q + 1) * (|t| + 2))) :=
          mul_le_mul_of_nonneg_left hlogB (by positivity)
      _ ≤ (κ + 44795000 / R) * K' * Real.log ((Q + 1) * (|t| + 2)) := by
          have : 0 ≤ κ * K' * Real.log ((Q + 1) * (|t| + 2)) := by positivity
          nlinarith

/-- `far_point_bound` (`LogDerivBound`) for a disc of any radii `r₁ ≤ r₂`. -/
theorem far_point_bound_r {g : ℂ → ℂ} {Z : Finset ℂ} {s₀ s : ℂ} {C Lg dl r₁ r₂ : ℝ} (hdl : 0 < dl) (hr : r₁ ≤ r₂)
    (hZ2 : ∀ ρ : ℂ, g ρ = 0 → ‖ρ - s₀‖ ≤ r₂ → ρ ∈ Z)
    (hZc : ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℝ) ≤ C * Lg)
    (hZe : ∀ s : ℂ, ‖s - s₀‖ ≤ r₁ → g s ≠ 0 →
      ‖logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ ≤ C * Lg)
    (hs : ‖s - s₀‖ ≤ r₁) (hfar : ∀ ρ ∈ Z, dl ≤ |s.im - ρ.im|) :
    g s ≠ 0 ∧ ‖logDeriv g s‖ ≤ C * Lg + C * Lg / dl := by
  have hgs : g s ≠ 0 := by
    intro h
    have hmem := hZ2 s h (hs.trans hr)
    have := hfar s hmem
    rw [sub_self, abs_zero] at this
    linarith
  refine ⟨hgs, ?_⟩
  have hfar' : ∀ ρ ∈ Z, dl ≤ ‖s - ρ‖ := fun ρ hρ =>
    (hfar ρ hρ).trans (by simpa using Complex.abs_im_le_norm (s - ρ))
  calc ‖logDeriv g s‖ ≤ ‖logDeriv g s - ∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ +
        ‖∑ ρ ∈ Z, (analyticOrderNatAt g ρ : ℂ) / (s - ρ)‖ := norm_le_norm_sub_add _ _
    _ ≤ C * Lg + C * Lg / dl :=
        add_le_add (hZe s hs hgs) ((norm_sum_div_le hdl hfar').trans (div_le_div_of_nonneg_right hZc hdl.le))

/-- A zero of `L(s, χ)` within `22R/25` of `3/2 + it` is on the line: its real part is at least `3/2 − 1.364 > 0`. -/
theorem re_half_of_mem (χ : DirichletCharacter ℂ Q) (hχ : χ ≠ 1) {ρ : ℂ} {t : ℝ}
    (hρ : DirichletCharacter.LFunction χ ρ = 0) (hd : ‖ρ - (3 / 2 + t * I)‖ ≤ 22 / 25 * (31 / 20)) :
    ρ.re = 1 / 2 := by
  refine zero_re_L χ hχ ?_ hρ
  have := Complex.abs_re_le_norm (ρ - (3 / 2 + t * I))
  have hre : (ρ - (3 / 2 + t * I)).re = ρ.re - 3 / 2 := by simp
  rw [hre] at this
  have := (abs_le.mp (this.trans hd)).1
  norm_num at this ⊢; linarith

/-- **The zero density of `L(s, χ)`**: `#{ρ : 0 < β < 1, |γ − t| ≤ 1} ≤ C log(|t| + 2)`, from the discs at `t ± ½`. -/
theorem zero_density_L : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), χ ≠ 1 → ∀ t : ℝ,
    countNear (DirichletCharacter.LFunction χ) t ≤ C * Real.log ((Q + 1) * (|t| + 2)) := by
  classical
  obtain ⟨C, hC, hd⟩ := disc_data_L
  refine ⟨4 * C, by positivity, fun Q _ χ hχ t => ?_⟩
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  obtain ⟨Z₁, -, hZ₁, hc₁, -⟩ := hd Q χ hχ (t - 1 / 2)
  obtain ⟨Z₂, -, hZ₂, hc₂, -⟩ := hd Q χ hχ (t + 1 / 2)
  rw [countNear_eq_of _ (entireOne_L χ hχ) t]
  have hsub : ((zerosBox_finite_of _ (entireOne_L χ hχ) (|t| + 1)).subset (zerosNear_subset _ t)).toFinset ⊆
      Z₁ ∪ Z₂ := by
    intro ρ hρ
    rw [Set.Finite.mem_toFinset] at hρ
    obtain ⟨h0, h1, -, h3⟩ := hρ
    have hre := zero_re_L χ hχ h1 h0
    have key : ∀ c : ℝ, |ρ.im - c| ≤ 1 / 2 → ‖ρ - (3 / 2 + c * I)‖ ≤ 22 / 25 * (31 / 20) := by
      intro c hc
      have hsq : ‖ρ - (3 / 2 + c * I)‖ ^ 2 = (ρ.re - 3 / 2) ^ 2 + (ρ.im - c) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
      have hb : (ρ.im - c) ^ 2 ≤ 1 / 4 := by have := abs_le.mp hc; nlinarith
      have hle : ‖ρ - (3 / 2 + c * I)‖ ^ 2 ≤ (22 / 25 * (31 / 20)) ^ 2 := by
        rw [hsq, hre]; norm_num; linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp hle
    rw [Finset.mem_union]
    rcases le_or_gt ρ.im t with h | h
    · left
      refine hZ₁ ρ h0 (key _ ?_)
      rw [abs_le]; have := abs_le.mp h3; constructor <;> linarith
    · right
      refine hZ₂ ρ h0 (key _ ?_)
      rw [abs_le]; have := abs_le.mp h3; constructor <;> linarith
  have hu := Finset.sum_union_inter (s₁ := Z₁) (s₂ := Z₂)
    (f := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ))
  have hi : 0 ≤ ∑ ρ ∈ Z₁ ∩ Z₂, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun ρ => (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ)) (fun _ _ _ => Nat.cast_nonneg _)
  -- `log(|t ∓ ½| + 2) ≤ 2 log(|t| + 2)`
  have hl2 : ∀ c : ℝ, |c| ≤ 1 / 2 →
      Real.log ((Q + 1) * (|t + c| + 2)) ≤ 2 * Real.log ((Q + 1) * (|t| + 2)) := by
    intro c hc
    have h0 : |t + c| + 2 ≤ 5 / 4 * (|t| + 2) := by
      have := abs_add_le t c; linarith [abs_nonneg t]
    have h1 : (Q + 1) * (|t + c| + 2) ≤ 5 / 4 * ((Q + 1) * (|t| + 2)) := by nlinarith
    have h2 : Real.log ((Q + 1) * (|t + c| + 2)) ≤ Real.log (5 / 4) + Real.log ((Q + 1) * (|t| + 2)) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      exact Real.log_le_log (by positivity) h1
    have h3 : Real.log (5 / 4) ≤ Real.log ((Q + 1) * (|t| + 2)) :=
      Real.log_le_log (by norm_num) (by nlinarith [abs_nonneg t])
    linarith
  have e1 : t - 1 / 2 = t + (-(1 / 2)) := by ring
  have b1 := hl2 (-(1 / 2)) (by rw [abs_neg, abs_of_pos (by norm_num)])
  have b2 := hl2 (1 / 2) (by rw [abs_of_pos (by norm_num)])
  rw [← e1] at b1
  have c1 := mul_le_mul_of_nonneg_left b1 hC
  have c2 := mul_le_mul_of_nonneg_left b2 hC
  linarith

/-- **`L′/L` on the line `Re s = ¼`**: `L(¼ + it, χ) ≠ 0` and `|L′/L(¼ + it, χ)| ≤ C log(|t| + 2)`. -/
theorem logDeriv_left_line_L : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), χ ≠ 1 → ∀ t : ℝ,
    DirichletCharacter.LFunction χ ((1 / 4 : ℝ) + t * I) ≠ 0 ∧
      ‖logDeriv (DirichletCharacter.LFunction χ) ((1 / 4 : ℝ) + t * I)‖ ≤ C * Real.log ((Q + 1) * (|t| + 2)) := by
  obtain ⟨C, hC, hd⟩ := disc_data_L
  refine ⟨5 * C, by positivity, fun Q _ χ hχ t => ?_⟩
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  obtain ⟨Z, hZ0, -, hZc, hZe⟩ := hd Q χ hχ t
  set s : ℂ := (1 / 4 : ℝ) + t * I with hs
  have hsre : s.re = 1 / 4 := by simp [hs]
  have hgs : DirichletCharacter.LFunction χ s ≠ 0 := by
    intro h
    have := zero_re_L χ hχ (by rw [hsre]; norm_num) h
    rw [hsre] at this; norm_num at this
  have hdist : ‖s - (3 / 2 + t * I)‖ ≤ 83 / 100 * (31 / 20) := by
    have e : s - (3 / 2 + t * I) = ((-5 / 4 : ℝ) : ℂ) := by rw [hs]; push_cast; ring
    rw [e, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hfar : ∀ ρ ∈ Z, (1 / 4 : ℝ) ≤ ‖s - ρ‖ := by
    intro ρ hρ
    have hre := re_half_of_mem χ hχ (hZ0 ρ hρ).1 (hZ0 ρ hρ).2
    have h1 := Complex.abs_re_le_norm (s - ρ)
    rw [Complex.sub_re, hsre, hre] at h1
    refine le_trans ?_ h1
    norm_num
  have hL0 : 0 ≤ Real.log ((Q + 1) * (|t| + 2)) := Real.log_nonneg (by nlinarith [abs_nonneg t])
  refine ⟨hgs, ?_⟩
  have h1 := hZe s hdist hgs
  have h2 := norm_sum_div_le (g := DirichletCharacter.LFunction χ) (by norm_num : (0 : ℝ) < 1 / 4) hfar
  calc ‖logDeriv (DirichletCharacter.LFunction χ) s‖
      ≤ ‖logDeriv (DirichletCharacter.LFunction χ) s -
          ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖ +
        ‖∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℂ) / (s - ρ)‖ := norm_le_norm_sub_add _ _
    _ ≤ C * Real.log ((Q + 1) * (|t| + 2)) + (C * Real.log ((Q + 1) * (|t| + 2))) / (1 / 4) := by
        refine add_le_add h1 (h2.trans ?_)
        exact div_le_div_of_nonneg_right hZc (by norm_num)
    _ = 5 * C * Real.log ((Q + 1) * (|t| + 2)) := by ring

/-- `‖(σ ± iT) − (3/2 ± i(Y + 1/8))‖ ≤ 83R/100` for `¼ ≤ σ ≤ 2`, `Y ≤ T ≤ Y + ¼`. -/
theorem norm_sub_center_le_L {σ T Y : ℝ} (hσ1 : 1 / 4 ≤ σ) (hσ2 : σ ≤ 2) (hT1 : Y ≤ T) (hT2 : T ≤ Y + 1 / 4) :
    ‖((σ : ℂ) + T * I) - (3 / 2 + ((Y + 1 / 8 : ℝ) : ℂ) * I)‖ ≤ 83 / 100 * (31 / 20) ∧
    ‖((σ : ℂ) - T * I) - (3 / 2 + ((-(Y + 1 / 8) : ℝ) : ℂ) * I)‖ ≤ 83 / 100 * (31 / 20) := by
  have key : ∀ z : ℂ, z.re = σ - 3 / 2 → |z.im| ≤ 1 / 8 → ‖z‖ ≤ 83 / 100 * (31 / 20) := by
    intro z hre him
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hb1 : z.re ^ 2 ≤ 25 / 16 := by rw [hre]; nlinarith
    have hb2 : z.im ^ 2 ≤ 1 / 64 := by
      have := abs_le.mp him; nlinarith
    have hle : ‖z‖ ^ 2 ≤ (83 / 100 * (31 / 20)) ^ 2 := by rw [hsq]; norm_num; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) (by norm_num)).mp hle
  constructor
  · refine key _ (by simp) ?_
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    norm_num
    rw [abs_le]; constructor <;> linarith
  · refine key _ (by simp) ?_
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im]
    norm_num
    rw [abs_le]; constructor <;> linarith

/-- **Good heights for `L(s, χ)`**: in every `[Y, Y + 1]`, `Y ≥ 2`, a `T` with `L(σ ± iT, χ) ≠ 0` and
`|L′/L(σ ± iT)| ≤ C log²(Y + 3)` for `¼ ≤ σ ≤ 2`. The discs at `3/2 ± i(Y + 1/8)` hold `O(log Y)` zeros; Zeta23's
`exists_far_point` on the ordinates scaled by `4` puts `T` in `[Y, Y + ¼]`, at distance `≥ 1/(8(#S + 1))` from them. -/
theorem good_height_L : ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q), χ ≠ 1 → ∀ Y : ℝ, 2 ≤ Y →
    ∃ T : ℝ, Y ≤ T ∧ T ≤ Y + 1 ∧ ∀ σ : ℝ, 1 / 4 ≤ σ → σ ≤ 2 →
      (DirichletCharacter.LFunction χ (σ + T * I) ≠ 0 ∧
        ‖logDeriv (DirichletCharacter.LFunction χ) (σ + T * I)‖ ≤ C * Real.log ((Q + 1) * (Y + 3)) ^ 2) ∧
      (DirichletCharacter.LFunction χ (σ - T * I) ≠ 0 ∧
        ‖logDeriv (DirichletCharacter.LFunction χ) (σ - T * I)‖ ≤ C * Real.log ((Q + 1) * (Y + 3)) ^ 2) := by
  classical
  obtain ⟨C, hC, hd⟩ := disc_data_L
  refine ⟨16 * C ^ 2 + 9 * C, by positivity, fun Q _ χ hχ Y hY => ?_⟩
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q)
  obtain ⟨Zp, hZp0, hZp2, hZpc, hZpe⟩ := hd Q χ hχ (Y + 1 / 8)
  obtain ⟨Zm, hZm0, hZm2, hZmc, hZme⟩ := hd Q χ hχ (-(Y + 1 / 8))
  set Lg := Real.log ((Q + 1) * (Y + 1 / 8 + 2)) with hL
  have hL1 : 1 ≤ Lg := by
    rw [hL, Real.le_log_iff_exp_le (by nlinarith)]
    nlinarith [Real.exp_one_lt_d9]
  have hLY : Lg ≤ Real.log ((Q + 1) * (Y + 3)) :=
    Real.log_le_log (by nlinarith) (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have habs : |Y + 1 / 8| + 2 = Y + 1 / 8 + 2 := by rw [abs_of_nonneg (by linarith)]
  have habs' : |(-(Y + 1 / 8))| + 2 = Y + 1 / 8 + 2 := by rw [abs_neg, habs]
  rw [habs] at hZpc hZpe
  rw [habs'] at hZmc hZme
  set S : Finset ℝ := Zp.image Complex.im ∪ Zm.image (fun ρ => -ρ.im) with hS
  set S4 : Finset ℝ := S.image (fun y => 4 * y) with hS4
  have hcardZ : ∀ Z : Finset ℂ, (∀ ρ ∈ Z, DirichletCharacter.LFunction χ ρ = 0) →
      (Z.card : ℝ) ≤ ∑ ρ ∈ Z, (analyticOrderNatAt (DirichletCharacter.LFunction χ) ρ : ℝ) := by
    intro Z hZ
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun ρ hρ => ?_
    exact_mod_cast one_le_order_of (entireOne_L χ hχ) (hZ ρ hρ)
  have hcard : (S4.card : ℝ) ≤ 2 * C * Lg := by
    have h1 : S4.card ≤ Zp.card + Zm.card :=
      Finset.card_image_le.trans ((Finset.card_union_le _ _).trans
        (add_le_add Finset.card_image_le Finset.card_image_le))
    have h2 : (S4.card : ℝ) ≤ Zp.card + Zm.card := by exact_mod_cast h1
    linarith [hcardZ Zp (fun ρ hρ => (hZp0 ρ hρ).1), hcardZ Zm (fun ρ hρ => (hZm0 ρ hρ).1)]
  obtain ⟨R', hR1, hR2, hfar⟩ := Zeta23.WeilEF.exists_far_point S4 (4 * Y)
  set T : ℝ := R' / 4 with hT
  set dl : ℝ := 1 / (8 * ((S4.card : ℝ) + 1)) with hdl
  have hdl0 : 0 < dl := by positivity
  have hfarS : ∀ y ∈ S, dl ≤ |T - y| := by
    intro y hy
    have h := hfar (4 * y) (Finset.mem_image_of_mem _ hy)
    have e : |R' - 4 * y| = 4 * |T - y| := by
      rw [hT, show R' - 4 * y = 4 * (R' / 4 - y) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    rw [e] at h
    rw [hdl]
    have : 1 / (8 * ((S4.card : ℝ) + 1)) = 1 / (2 * ((S4.card : ℝ) + 1)) / 4 := by
      rw [div_div]; congr 1; ring
    rw [this, div_le_iff₀ (by norm_num)]
    linarith
  have hfinal : C * Lg + C * Lg / dl ≤ (16 * C ^ 2 + 9 * C) * Real.log ((Q + 1) * (Y + 3)) ^ 2 := by
    have e : C * Lg / dl = C * Lg * (8 * ((S4.card : ℝ) + 1)) := by rw [hdl]; field_simp
    rw [e]
    have hCL : 0 ≤ C * Lg := by positivity
    have h1 : C * Lg + C * Lg * (8 * ((S4.card : ℝ) + 1)) ≤ (16 * C ^ 2 + 9 * C) * Lg ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hcard hCL]
    have h2 : Lg ^ 2 ≤ Real.log ((Q + 1) * (Y + 3)) ^ 2 := pow_le_pow_left₀ (by linarith) hLY 2
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 16 * C ^ 2 + 9 * C)
    linarith
  have hT1 : Y ≤ T := by rw [hT]; linarith
  have hT2 : T ≤ Y + 1 / 4 := by rw [hT]; linarith
  refine ⟨T, hT1, by linarith, fun σ hσ1 hσ2 => ?_⟩
  obtain ⟨hdp, hdm⟩ := norm_sub_center_le_L hσ1 hσ2 hT1 hT2
  constructor
  · have hf : ∀ ρ ∈ Zp, dl ≤ |((σ : ℂ) + T * I).im - ρ.im| := by
      intro ρ hρ
      have := hfarS ρ.im (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hρ))
      simpa using this
    obtain ⟨h1, h2⟩ := far_point_bound_r hdl0 (by norm_num) hZp2 hZpc hZpe hdp hf
    exact ⟨h1, h2.trans hfinal⟩
  · have hf : ∀ ρ ∈ Zm, dl ≤ |((σ : ℂ) - T * I).im - ρ.im| := by
      intro ρ hρ
      have := hfarS (-ρ.im) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hρ))
      have e : ((σ : ℂ) - T * I).im - ρ.im = -(T - -ρ.im) := by simp; ring
      rw [e, abs_neg]
      exact this
    obtain ⟨h1, h2⟩ := far_point_bound_r hdl0 (by norm_num) hZm2 hZmc hZme hdm hf
    exact ⟨h1, h2.trans hfinal⟩

end RH.PrimesInAP

end
