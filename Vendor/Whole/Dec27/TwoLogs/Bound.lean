import Vendor.Whole.Dec27.TwoLogs.ZeroLemma
import Vendor.Whole.Dec27.TwoLogs.Core
import Vendor.Whole.Dec27.TwoLogs.Assemble
import Vendor.Whole.Dec27.TwoLogs.Easy

/-!
# The two-log bound for 2 and 3

Blueprint `dag/plans/2026-12-27_two_logs_blueprint.md`. For all `b₁, b₂ ≥ 1`,

  `|b₁ log 2 − b₂ log 3| ≥ exp(−3·10⁶ L⁴)`,   `L = max(41, ⌈log max(b₁, b₂)⌉)`   (`twoLog_lower`).

The main case (`twoLog_lower_main`: coprime, `b₂ < b₁ ≤ 2 b₂`, `b₁ ≥ 72 L`) is the clock determinant: the zero lemma
(`RH.TwoLogs.zero_lemma`) makes the rows of the integer clock matrix independent, a square minor has nonzero determinant
(`exists_cols_det_ne_zero`), its determinant is at least 1 and at most the analytic plus the perturbation term
(`clock_core`), and the numbers give the bound (`twoLog_lower_of_core`). The other cases are elementary: `b₁ ≤ b₂` or
`b₁ > 2 b₂` make `|Λ|` at least `log(3/2)`, and small `b₁` is Liouville's floor (`twoLog_liouville`). The general case divides by
the gcd (`twoLog_lower`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwoLogs

open Real Finset

/-! ## 1. The main case: the clock determinant -/

/-- `Σ_{k < K} k ≤ K²/2` in `ℝ`. -/
theorem sum_fin_le (K : ℕ) : (∑ k : Fin K, ((k : ℕ) : ℝ)) ≤ (K : ℝ) ^ 2 / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => (k : ℝ)) K]
  have h := Finset.sum_range_id_mul_two K
  have h' : (∑ i ∈ Finset.range K, (i : ℝ)) * 2 = (K : ℝ) * ((K : ℝ) - 1) := by
    have : ((∑ i ∈ Finset.range K, i : ℕ) : ℝ) * 2 = ((K * (K - 1) : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK; simp
    · rw [Nat.cast_sub hK] at this; simpa using this
  nlinarith [sq_nonneg (K : ℝ)]

/-- **The main case.** Coprime `b₁, b₂ ≥ 1` with `b₂ < b₁ ≤ 2 b₂`, `L ≥ 41`, `log b₂ ≤ L`, `72 L ≤ b₁`:
`|b₁ log 2 − b₂ log 3| ≥ exp(−3·10⁶ L⁴)`. -/
theorem twoLog_lower_main {b₁ b₂ L : ℕ} (hb₂ : 0 < b₂) (hcop : Nat.Coprime b₁ b₂) (hL : 41 ≤ L)
    (hlb : log (b₂ : ℝ) ≤ L) (h12 : b₁ ≤ 2 * b₂) (hRb : 72 * L ≤ b₁) :
    exp (-(3000000 * (L : ℝ) ^ 4)) ≤ |twoLog b₁ b₂| := by
  have hRle := gridR_le hL
  -- the zero lemma
  have hzero := zero_lemma (b₁ := b₁) (b₂ := b₂) (K := 2000 * L) (L := L) (R := gridSide L) (S := gridSide L)
    (R' := boxSide L) (S' := boxSide L) hb₂ hcop (hRle.trans hRb) (boxSide_pos L) (boxSide_pos L)
    (boxSide_le_gridSide L) (boxSide_le_gridSide L) (box_cond L) (count_cond L)
  -- the full matrix and its independent rows
  set Mfull : Matrix (Fin (2000 * L) × Fin L) (Fin (gridSide L) × Fin (gridSide L)) ℂ :=
    Matrix.of fun p q => ((clockEntry b₁ b₂ p.1 p.2 q.1 q.2 : ℤ) : ℂ) with hMfull
  have hli : LinearIndependent ℂ (fun i => Mfull i) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    have hc := hzero (fun k l => g (k, l)) (fun r hr s hs => by
      have h := congrFun hg (⟨r, hr⟩, ⟨s, hs⟩)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hMfull, Matrix.of_apply] at h
      rw [Fintype.sum_prod_type] at h
      unfold clockEval
      rw [← h]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [clockEntry]
      push_cast
      ring)
    exact congrFun (congrFun hc p.1) p.2
  obtain ⟨f, -, hfdet⟩ := exists_cols_det_ne_zero Mfull hli
  -- reindex the rows and columns by `Fin N`
  set N := 2000 * L * L with hNdef
  let e : Fin N ≃ Fin (2000 * L) × Fin L := finProdFinEquiv.symm
  set κ : Fin N → ℕ := fun i => ((e i).1 : ℕ) with hκ
  set lam : Fin N → ℕ := fun i => ((e i).2 : ℕ) with hlam
  set r : Fin N → ℕ := fun j => ((f (e j)).1 : ℕ) with hr
  set s : Fin N → ℕ := fun j => ((f (e j)).2 : ℕ) with hs
  have hdet : (Matrix.of fun i j => clockEntry b₁ b₂ (κ i) (lam i) (r j) (s j)).det ≠ 0 := by
    intro h0
    apply hfdet
    have hmap : (Matrix.of fun i j => clockEntry b₁ b₂ (κ i) (lam i) (r j) (s j)).map (Int.cast : ℤ → ℂ) =
        (Mfull.submatrix id f).submatrix e e := by
      ext i j
      simp [hMfull, hκ, hlam, hr, hs]
    have h1 := Int.cast_det (Matrix.of fun i j => clockEntry b₁ b₂ (κ i) (lam i) (r j) (s j)) (R := ℂ)
    rw [h0, hmap, Matrix.det_submatrix_equiv_self] at h1
    simpa using h1.symm
  -- the core inequality
  have hL' : (41 : ℝ) ≤ L := by exact_mod_cast hL
  have hR1 : 1 ≤ gridSide L := le_trans (boxSide_pos L) (boxSide_le_gridSide L)
  have hR1' : (1 : ℝ) ≤ gridSide L := by exact_mod_cast hR1
  have hRL : (gridSide L : ℝ) ≤ 72 * L := by exact_mod_cast hRle
  set W : ℝ := 3 * gridSide L with hWdef
  set ρ : ℝ := exp 2 * W with hρdef
  set D : ℝ := L * gridSide L with hDdef
  have hW1 : (1 : ℝ) ≤ W := by rw [hWdef]; linarith
  have hWρ : W ≤ ρ := by rw [hρdef]; nlinarith [Real.add_one_le_exp 2]
  have hq : (b₁ : ℝ) / b₂ ≤ 2 := by
    rw [div_le_iff₀ (by exact_mod_cast hb₂)]
    exact_mod_cast h12
  have hpt : ∀ j, clockPoint b₁ b₂ (r j) (s j) ≤ W := by
    intro j
    unfold clockPoint
    have hrj : (r j : ℝ) ≤ gridSide L := by exact_mod_cast (f (e j)).1.isLt.le
    have hsj : (s j : ℝ) ≤ gridSide L := by exact_mod_cast (f (e j)).2.isLt.le
    have hq0 : 0 ≤ (b₁ : ℝ) / b₂ := by positivity
    have : (s j : ℝ) * ((b₁ : ℝ) / b₂) ≤ gridSide L * 2 := mul_le_mul hsj hq hq0 (by positivity)
    rw [hWdef]
    linarith
  have hD : ∀ i j, ((lam i * s j : ℕ) : ℝ) ≤ D := by
    intro i j
    push_cast
    have hli' : (lam i : ℝ) ≤ L := by exact_mod_cast (e i).2.isLt.le
    have hsj : (s j : ℝ) ≤ gridSide L := by exact_mod_cast (f (e j)).2.isLt.le
    rw [hDdef]
    exact mul_le_mul hli' hsj (by positivity) (by positivity)
  have hcore := clock_core b₁ b₂ hb₂ κ lam r s (by linarith : (0 : ℝ) < W) hWρ hpt
    (by rw [hDdef]; positivity) hD hdet
  -- collect the products
  have hprodb : (∏ i, (b₂ : ℝ) ^ κ i) = (b₂ : ℝ) ^ (∑ i, κ i) := Finset.prod_pow_eq_pow_sum _ _ _
  have hprod2 : ∀ x : ℝ, 0 < x → (∏ i, (x ^ κ i * (2 : ℝ) ^ ((lam i : ℝ) * x))) =
      x ^ (∑ i, κ i) * (2 : ℝ) ^ (((∑ i, lam i : ℕ) : ℝ) * x) := by
    intro x hx
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Real.rpow_sum_of_pos (by norm_num)]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  rw [hprodb, hprod2 ρ (by linarith), hprod2 W (by linarith)] at hcore
  -- the sums
  have hsumκ : ((∑ i, κ i : ℕ) : ℝ) ≤ L * (2000 * L) ^ 2 / 2 := by
    have e1 : (∑ i, κ i) = ∑ p : Fin (2000 * L) × Fin L, (p.1 : ℕ) := by
      rw [hκ]
      exact Equiv.sum_comp e (fun p => (p.1 : ℕ))
    rw [e1, Fintype.sum_prod_type]
    push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h := sum_fin_le (2000 * L)
    push_cast at h
    rw [← Finset.mul_sum]
    calc (L : ℝ) * (∑ x : Fin (2000 * L), ((x : ℕ) : ℝ)) ≤ L * ((2000 * L : ℝ) ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = L * (2000 * L) ^ 2 / 2 := by ring
  have hsumlam : ((∑ i, lam i : ℕ) : ℝ) ≤ (2000 * L) * (L : ℝ) ^ 2 / 2 := by
    have e1 : (∑ i, lam i) = ∑ p : Fin (2000 * L) × Fin L, (p.2 : ℕ) := by
      rw [hlam]
      exact Equiv.sum_comp e (fun p => (p.2 : ℕ))
    rw [e1, Fintype.sum_prod_type]
    push_cast
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h := sum_fin_le L
    have h0 : (0 : ℝ) ≤ 2000 * L := by positivity
    calc ((2000 * L : ℕ) : ℝ) * ∑ x : Fin L, ((x : ℕ) : ℝ) ≤ (2000 * L) * ((L : ℝ) ^ 2 / 2) := by
          push_cast
          exact mul_le_mul_of_nonneg_left h h0
      _ = (2000 * L) * (L : ℝ) ^ 2 / 2 := by ring
  have hN : (N : ℝ) = 2000 * (L : ℝ) ^ 2 := by rw [hNdef]; push_cast; ring
  have hT : 2 * ((N * (N - 1) / 2 : ℕ) : ℝ) = N * (N - 1) := by
    have hev : 2 ∣ N * (N - 1) := (Nat.even_mul_pred_self N).two_dvd
    have h1 : (N * (N - 1) / 2) * 2 = N * (N - 1) := Nat.div_mul_cancel hev
    have hN1 : 1 ≤ N := by rw [hNdef]; nlinarith
    have : ((N * (N - 1) / 2 : ℕ) : ℝ) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
      have h2 : (((N * (N - 1) / 2) * 2 : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) := by rw [h1]
      push_cast [Nat.cast_sub hN1] at h2
      linarith
    linarith
  have hb₂R : (1 : ℝ) ≤ b₂ := by exact_mod_cast hb₂
  exact twoLog_lower_of_core (N := N) hL' hN hT hsumκ hsumlam hb₂R hlb hW1
    (by rw [hWdef]; linarith) hρdef (by rw [hDdef]; positivity) (by rw [hDdef]; nlinarith) (abs_nonneg _) hcore

/-! ## 2. Every `b₁, b₂` -/

/-- `L = max(41, ⌈log max(b₁, b₂)⌉)`. -/
def twoLogL (b₁ b₂ : ℕ) : ℕ := max 41 ⌈log ((max b₁ b₂ : ℕ) : ℝ)⌉₊

theorem twoLogL_ge (b₁ b₂ : ℕ) : 41 ≤ twoLogL b₁ b₂ := le_max_left _ _

theorem log_le_twoLogL {b₁ b₂ : ℕ} (hb₂ : 0 < b₂) : log (b₂ : ℝ) ≤ twoLogL b₁ b₂ := by
  have h1 : log (b₂ : ℝ) ≤ log ((max b₁ b₂ : ℕ) : ℝ) :=
    log_le_log (by exact_mod_cast hb₂) (by exact_mod_cast le_max_right b₁ b₂)
  have h2 : log ((max b₁ b₂ : ℕ) : ℝ) ≤ ⌈log ((max b₁ b₂ : ℕ) : ℝ)⌉₊ := Nat.le_ceil _
  have h3 : (⌈log ((max b₁ b₂ : ℕ) : ℝ)⌉₊ : ℝ) ≤ twoLogL b₁ b₂ := by exact_mod_cast le_max_right _ _
  linarith

theorem twoLogL_mono {b₁ b₂ c₁ c₂ : ℕ} (hc₁ : 0 < c₁) (h₁ : c₁ ≤ b₁) (h₂ : c₂ ≤ b₂) :
    twoLogL c₁ c₂ ≤ twoLogL b₁ b₂ := by
  unfold twoLogL
  apply max_le_max le_rfl
  apply Nat.ceil_mono
  apply log_le_log (by exact_mod_cast lt_of_lt_of_le hc₁ (le_max_left c₁ c₂))
  exact_mod_cast max_le_max h₁ h₂

/-- `exp(−3·10⁶ L⁴) ≤ 1/3` for `L ≥ 41`. -/
theorem target_le_third {L : ℝ} (hL : 41 ≤ L) : exp (-(3000000 * L ^ 4)) ≤ 1 / 3 := by
  have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith)
  have h1 : exp (-(3000000 * L ^ 4)) ≤ exp (-2) := exp_le_exp.2 (by linarith)
  have h2 : exp (-2 : ℝ) ≤ 1 / 3 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos 2) (by norm_num)]
    have := Real.add_one_le_exp (2 : ℝ)
    norm_num
    linarith
  linarith

/-- **The coprime case.** -/
theorem twoLog_lower_coprime {b₁ b₂ : ℕ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hcop : Nat.Coprime b₁ b₂) :
    exp (-(3000000 * (twoLogL b₁ b₂ : ℝ) ^ 4)) ≤ |twoLog b₁ b₂| := by
  have hL := twoLogL_ge b₁ b₂
  have hL' : (41 : ℝ) ≤ twoLogL b₁ b₂ := by exact_mod_cast hL
  rcases le_or_gt b₁ b₂ with h | h
  · exact (target_le_third hL').trans (twoLog_abs_of_le hb₂ h)
  rcases lt_or_ge (2 * b₂) b₁ with h2 | h2
  · exact (target_le_third hL').trans (twoLog_abs_of_gt h2)
  rcases lt_or_ge b₁ (72 * twoLogL b₁ b₂) with h3 | h3
  · exact twoLog_abs_of_small hL h h3
  · exact twoLog_lower_main hb₂ hcop hL (log_le_twoLogL hb₂) h2 h3

/-- **The two-log bound for 2 and 3.** For all `b₁, b₂ ≥ 1`:
`|b₁ log 2 − b₂ log 3| ≥ exp(−3·10⁶ L⁴)`, `L = max(41, ⌈log max(b₁, b₂)⌉)`. -/
theorem twoLog_lower (b₁ b₂ : ℕ) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) :
    exp (-(3000000 * (twoLogL b₁ b₂ : ℝ) ^ 4)) ≤ |twoLog b₁ b₂| := by
  set g := Nat.gcd b₁ b₂ with hgdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hb₁
  set c₁ := b₁ / g
  set c₂ := b₂ / g
  have hb₁c : b₁ = g * c₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left b₁ b₂)).symm
  have hb₂c : b₂ = g * c₂ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right b₁ b₂)).symm
  have hc₁ : 0 < c₁ := Nat.div_pos (Nat.gcd_le_left _ hb₁) hg
  have hc₂ : 0 < c₂ := Nat.div_pos (Nat.gcd_le_right _ hb₂) hg
  have hcop : Nat.Coprime c₁ c₂ := Nat.coprime_div_gcd_div_gcd hg
  have hc := twoLog_lower_coprime hc₁ hc₂ hcop
  have hscale : twoLog b₁ b₂ = g * twoLog c₁ c₂ := by
    unfold twoLog
    rw [hb₁c, hb₂c]
    push_cast
    ring
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have habs : |twoLog c₁ c₂| ≤ |twoLog b₁ b₂| := by
    rw [hscale, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < g)]
    nlinarith [abs_nonneg (twoLog c₁ c₂)]
  have hmono : twoLogL c₁ c₂ ≤ twoLogL b₁ b₂ :=
    twoLogL_mono hc₁ (by rw [hb₁c]; exact Nat.le_mul_of_pos_left _ hg) (by rw [hb₂c]; exact Nat.le_mul_of_pos_left _ hg)
  have hmono' : ((twoLogL c₁ c₂ : ℕ) : ℝ) ≤ twoLogL b₁ b₂ := by exact_mod_cast hmono
  have h41 : (0 : ℝ) ≤ twoLogL c₁ c₂ := Nat.cast_nonneg _
  have hpow : ((twoLogL c₁ c₂ : ℕ) : ℝ) ^ 4 ≤ (twoLogL b₁ b₂ : ℝ) ^ 4 := pow_le_pow_left₀ h41 hmono' 4
  calc exp (-(3000000 * (twoLogL b₁ b₂ : ℝ) ^ 4)) ≤ exp (-(3000000 * (twoLogL c₁ c₂ : ℝ) ^ 4)) :=
        exp_le_exp.2 (by linarith)
    _ ≤ |twoLog c₁ c₂| := hc
    _ ≤ |twoLog b₁ b₂| := habs

end RH.TwoLogs
