import Vendor.Whole.Dec25.InputJoins.DedekindFE
import Vendor.Whole.Dec25.InputJoins.DedekindFEFormula
import Vendor.Whole.Dec24.AlpogePortErh.PortErh
import Vendor.Whole.Dec12.VonKoch.NFLcm
import AlpogeZeros.P.M54508
import AlpogeZeros.P.M64436

/-!
# Weil positivity at every level for every number field

For every number field `K`, `Ξ_K = ξ_K/(2 ξ_K(0))` with `ξ_K = s(s − 1) Λ_K(s)` (`DedekindFE.lean`) has the shape of `ξ`:
`ZeroData Ξ_K` (`zeroData`), and on `Re s > 1`
`Ξ_K′/Ξ_K = 1/s + 1/(s − 1) + ½ log|d_K| + (r₁ + r₂) Γ_ℝ′/Γ_ℝ(s) + r₂ Γ_ℝ′/Γ_ℝ(s + 1) − Σ_n Λ_K(n) n^{−s}` (`fieldLine`).
So the Weil form of `ζ_K`,
`W_K(g) = 2 M₀(g)² + (1/π) ∫₀^∞ ĝ² (log|d_K| + (r₁ + r₂) k + r₂ k_odd) − 2 Σ_{n ≤ x} Λ_K(n) n^{−½} A_g(log n)`,
is the sum over the zeros of `ξ_K` (`explicit_formula_field`), and by ERH it is `≥ 0` on every window at every level
(`weil_nonneg_field`).

Used by name:
* `RH.AlpogePortErh.erh` (`Vendor/Whole/Dec24/AlpogePortErh/PortErh.lean`): ERH for every number field. It gives the strip
  and the line, and `g(1) ≠ 0`;
* `v648205.w931557 : w632576` (`Ports/AlpogeZeros/AlpogeZeros/P/M54508.lean`): `(s − 1) L(c, s)` has polynomial growth on
  `Re s ≥ −½`; at the trivial character `v648205.w043154.v122109 K`, whose `L` is `ζ_K` (`w618041`), it gives order one;
* `v648205.v481545.w870563`, `w404835`, `w721142`, `w485372`, `w448728` (`P/M64436.lean`, `P/M13335.lean`):
  `−ζ_K′/ζ_K = Σ Λ_K(n) n^{−s}`, `ζ_K ≠ 0` on `Re s > 1`, `0 ≤ Λ_K ≤ [K : ℚ] Λ`;
* `RH.NFIdeals.vonMangoldtK` (`Vendor/Whole/Dec12/VonKoch/NFIdealsDefs.lean`), the tree's `Λ_K`;
* `RH.FieldWeilLevels.LChi.norm_Gammaℝ_le`, `two_log_two_le`, `RH.FieldWeilLevels.Xi.ZeroData`.

New: `vonMangoldtK_eq_port` (the tree's `Λ_K` is the port's), the growth of `ξ_K` (`xiK_growth`), `zeroData`, `fieldLine`,
and the two theorems. The tree's class `RightLine` and `RH.FieldWeilLevels.Formula.weil_nonneg_of_line` do not cover a
general `K` (one Γ-factor, no poles, `|c| ≤ Λ`), so `DedekindFEFormula.weil_nonneg_of_line` is used.
-/

set_option autoImplicit false

noncomputable section

namespace RH.InputJoins.DedekindFE

open NumberField NumberField.InfinitePlace Complex IsDedekindDomain
open RH.Thesis RH.FieldWeilLevels.Xi RH.FieldWeilLevels.ExplicitFormulaWindows
open RH.InputJoins.DedekindFE.Formula (FieldLine weilFormF)
open scoped ArithmeticFunction

/-! ## The von Mangoldt function -/

/-- The tree's von Mangoldt function of `K` is the one of Alpöge's port. -/
theorem vonMangoldtK_eq_port (K : Type) [Field K] [NumberField K] (n : ℕ) :
    RH.NFIdeals.vonMangoldtK K n = v648205.v481545.w253713 K n := by
  classical
  unfold RH.NFIdeals.vonMangoldtK v648205.v481545.w253713
  obtain ⟨S, hS⟩ : ∃ S : Set (HeightOneSpectrum (𝓞 K)),
      ∀ v, v ∈ S ↔ ∃ k, 1 ≤ k ∧ Ideal.absNorm v.asIdeal ^ k = n :=
    ⟨{v | ∃ k, 1 ≤ k ∧ Ideal.absNorm v.asIdeal ^ k = n}, fun _ => Iff.rfl⟩
  have hin : ∀ v : HeightOneSpectrum (𝓞 K),
      (∑ k ∈ Finset.Icc 1 n, if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0)
        = ∑ᶠ (_ : v ∈ S), Real.log (Ideal.absNorm v.asIdeal) := by
    intro v
    have h2 := RH.NFIdeals.one_lt_absNorm_of_isPrime K v.isPrime v.ne_bot
    by_cases hv : v ∈ S
    · rw [finsum_eq_if, if_pos hv]
      obtain ⟨k, hk1, hk⟩ := (hS v).1 hv
      have hkn : k ≤ n := by rw [← hk]; exact (Nat.lt_pow_self h2).le
      rw [Finset.sum_eq_single k, if_pos hk]
      · intro j _ hj
        rw [if_neg]
        intro hjn
        exact hj (Nat.pow_right_injective h2 (hjn.trans hk.symm))
      · intro h
        exact absurd (Finset.mem_Icc.2 ⟨hk1, hkn⟩) h
    · rw [finsum_eq_if, if_neg hv]
      exact Finset.sum_eq_zero fun k hk => if_neg fun h => hv ((hS v).2 ⟨k, (Finset.mem_Icc.1 hk).1, h⟩)
  rw [finsum_congr hin, finsum_subtype_eq_finsum_cond (f := fun P : Ideal (𝓞 K) => Real.log (Ideal.absNorm P))
    (fun P => P.IsPrime ∧ P ≠ ⊥ ∧ ∃ k, 1 ≤ k ∧ Ideal.absNorm P ^ k = n)]
  symm
  exact finsum_mem_eq_of_bijOn (s := S)
    (t := {P : Ideal (𝓞 K) | P.IsPrime ∧ P ≠ ⊥ ∧ ∃ k, 1 ≤ k ∧ Ideal.absNorm P ^ k = n})
    (f := fun v => Real.log (Ideal.absNorm v.asIdeal)) (g := fun P => Real.log (Ideal.absNorm P))
    (fun v => v.asIdeal)
    ⟨fun v hv => ⟨v.isPrime, v.ne_bot, (hS v).1 hv⟩, fun v _ w _ h => HeightOneSpectrum.ext h,
      fun P hP => ⟨⟨P, hP.1, hP.2.1⟩, (hS _).2 hP.2.2, rfl⟩⟩ (fun _ _ => rfl)

/-! ## Order-one bounds on `Re s ≥ ½` -/

/-- `‖f(s)‖ ≤ exp(C ‖s‖ log ‖s‖)` for `Re s ≥ ½`, `‖s‖ ≥ 2`. -/
def OrdOne (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 1 / 2 ≤ s.re → 2 ≤ ‖s‖ → ‖f s‖ ≤ Real.exp (C * (‖s‖ * Real.log ‖s‖))

theorem one_le_rlogr {r : ℝ} (hr : 2 ≤ r) : 1 ≤ r * Real.log r := by
  have h := RH.FieldWeilLevels.LChi.two_log_two_le hr
  have := Real.log_two_gt_d9
  linarith

theorem half_le_log {r : ℝ} (hr : 2 ≤ r) : 1 / 2 ≤ Real.log r := by
  have h : Real.log 2 ≤ Real.log r := Real.log_le_log (by norm_num) hr
  have := Real.log_two_gt_d9
  linarith

theorem OrdOne.mul {f g : ℂ → ℂ} (hf : OrdOne f) (hg : OrdOne g) : OrdOne fun s => f s * g s := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C + D, add_nonneg hC hD, fun s h1 h2 => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add]
  exact mul_le_mul (hf s h1 h2) (hg s h1 h2) (norm_nonneg _) (Real.exp_nonneg _)

theorem OrdOne.pow {f : ℂ → ℂ} (hf : OrdOne f) (n : ℕ) : OrdOne fun s => f s ^ n := by
  induction n with
  | zero => exact ⟨0, le_rfl, fun s _ _ => by simp⟩
  | succ n ih =>
    have h := ih.mul hf
    simpa only [pow_succ] using h

theorem ordOne_id : OrdOne fun s => s := by
  refine ⟨1, zero_le_one, fun s _ h2 => ?_⟩
  have h0 : 0 < ‖s‖ := by linarith
  have hl := half_le_log h2
  calc ‖s‖ = Real.exp (Real.log ‖s‖) := (Real.exp_log h0).symm
    _ ≤ Real.exp (1 * (‖s‖ * Real.log ‖s‖)) := Real.exp_le_exp.2 (by nlinarith)

theorem ordOne_cpow {D : ℝ} (hD : 1 ≤ D) : OrdOne fun s => (D : ℂ) ^ (s / 2) := by
  have hl := Real.log_nonneg hD
  refine ⟨Real.log D, hl, fun s h1 h2 => ?_⟩
  have hs := half_le_log h2
  have hre := Complex.re_le_norm s
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Real.rpow_def_of_pos (by linarith)]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hl)
  have : (s / 2).re = s.re / 2 := by simp
  rw [this]
  nlinarith

theorem ordOne_gammaR {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : OrdOne fun s => Gammaℝ (s + a) := by
  refine ⟨33, by norm_num, fun s h1 h2 => ?_⟩
  set r := ‖s‖ with hr
  set w : ℂ := s + a with hw
  have hwre : w.re = s.re + a := by simp [hw]
  have hwre' : 1 / 2 ≤ w.re := by rw [hwre]; linarith
  have hwn : 1 / 2 ≤ ‖w‖ := hwre'.trans (Complex.re_le_norm w)
  have hw0 : w ≠ 0 := norm_pos_iff.1 (by linarith)
  have hsr : s.re ≤ r := Complex.re_le_norm s
  have hlr := half_le_log h2
  have hL := one_le_rlogr h2
  have h2' := RH.FieldWeilLevels.LChi.norm_Gammaℝ_le (w + 2) (by simp; linarith)
  have hre2 : (w + 2).re = w.re + 2 := by simp
  rw [hre2] at h2'
  have hle : w.re + 2 ≤ 3 * r := by rw [hwre]; linarith
  have hlog : Real.log (w.re + 2) ≤ 3 * Real.log r := by
    have e1 : Real.log (w.re + 2) ≤ Real.log (r ^ 3) := Real.log_le_log (by linarith) (by nlinarith [sq_nonneg r])
    rwa [Real.log_pow, Nat.cast_ofNat] at e1
  have hlog0 : 0 ≤ Real.log (w.re + 2) := Real.log_nonneg (by linarith)
  have hexp : 2 * (w.re + 2) * Real.log (w.re + 2) ≤ 18 * (r * Real.log r) := by
    calc 2 * (w.re + 2) * Real.log (w.re + 2) ≤ 2 * (3 * r) * (3 * Real.log r) :=
          mul_le_mul (by linarith) hlog hlog0 (by linarith)
      _ = _ := by ring
  have hG : ‖Gammaℝ w‖ * (‖w‖ / 2 / Real.pi) = ‖Gammaℝ (w + 2)‖ := by
    rw [Gammaℝ_add_two hw0, norm_div, norm_div, norm_mul, Complex.norm_real, Complex.norm_two,
      Real.norm_of_nonneg Real.pi_pos.le]
    ring
  have hpi : 1 / 16 ≤ ‖w‖ / 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    have := Real.pi_le_four
    linarith
  have h16 : (16 : ℝ) ≤ Real.exp (15 * (r * Real.log r)) := by
    have := Real.add_one_le_exp (15 * (r * Real.log r))
    linarith
  have hmain : ‖Gammaℝ w‖ ≤ 16 * ‖Gammaℝ (w + 2)‖ := by
    rw [← hG]
    nlinarith [norm_nonneg (Gammaℝ w), mul_le_mul_of_nonneg_left hpi (norm_nonneg (Gammaℝ w))]
  calc ‖Gammaℝ w‖ ≤ 16 * ‖Gammaℝ (w + 2)‖ := hmain
    _ ≤ Real.exp (15 * (r * Real.log r)) * Real.exp (18 * (r * Real.log r)) :=
        mul_le_mul h16 (h2'.trans (Real.exp_le_exp.2 hexp)) (norm_nonneg _) (Real.exp_nonneg _)
    _ = Real.exp (33 * (r * Real.log r)) := by rw [← Real.exp_add]; congr 1; ring

theorem ordOne_poly {f : ℂ → ℂ} {C B : ℝ} (h : ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B) :
    OrdOne f := by
  refine ⟨|C| + |B|, by positivity, fun s h1 h2 => ?_⟩
  have h0 : 0 < 1 + ‖s‖ := by linarith
  have hL := one_le_rlogr h2
  have hl := half_le_log h2
  have hlog : Real.log (1 + ‖s‖) ≤ ‖s‖ * Real.log ‖s‖ := by
    have e1 : Real.log (1 + ‖s‖) ≤ Real.log (‖s‖ ^ 2) := Real.log_le_log h0 (by nlinarith)
    rw [Real.log_pow, Nat.cast_ofNat] at e1
    nlinarith
  have hlog0 : 0 ≤ Real.log (1 + ‖s‖) := Real.log_nonneg (by linarith)
  have hC : C ≤ Real.exp (|C| * (‖s‖ * Real.log ‖s‖)) := by
    have e := Real.add_one_le_exp (|C| * (‖s‖ * Real.log ‖s‖))
    nlinarith [le_abs_self C, abs_nonneg C]
  have hB : (1 + ‖s‖) ^ B ≤ Real.exp (|B| * (‖s‖ * Real.log ‖s‖)) := by
    rw [Real.rpow_def_of_pos h0]
    refine Real.exp_le_exp.2 ?_
    calc Real.log (1 + ‖s‖) * B ≤ Real.log (1 + ‖s‖) * |B| := mul_le_mul_of_nonneg_left (le_abs_self B) hlog0
      _ ≤ (‖s‖ * Real.log ‖s‖) * |B| := mul_le_mul_of_nonneg_right hlog (abs_nonneg B)
      _ = _ := mul_comm _ _
  rw [add_mul, Real.exp_add]
  exact (h s (by linarith)).trans (mul_le_mul hC hB (Real.rpow_nonneg h0.le _) (Real.exp_nonneg _))

section Field

variable (K : Type) [Field K] [NumberField K]

/-! ## The continuation, with ERH and polynomial growth -/

/-- There is a continuation of `(s − 1) ζ_K`, and it has order one on `Re s ≥ ½` (`v648205.w931557` at the trivial
character). -/
theorem exists_continuation : ∃ g : ℂ → ℂ, IsContinuation K g ∧ OrdOne g := by
  obtain ⟨-, f, hf, hfe, C, B, hb⟩ := v648205.w931557 K (v648205.w043154.v122109 K)
  exact ⟨f, ⟨hf, fun s hs => by rw [hfe s hs, v648205.w043154.w618041]⟩, ordOne_poly hb⟩

variable {K}

/-- ERH for every continuation: a zero with `Re s > 0` is on `Re s = ½`. -/
theorem IsContinuation.zero_re {g : ℂ → ℂ} (hg : IsContinuation K g) {s : ℂ} (hs : 0 < s.re) (h : g s = 0) :
    s.re = 1 / 2 := by
  obtain ⟨Z, hd, he, hz⟩ := RH.AlpogePortErh.erh K
  rw [hg.unique ⟨hd, he⟩] at h
  exact hz s hs h

/-- **One continuation, for every number field, with everything the tree asks of it**: entire, `g(1) ≠ 0`, ERH on
`Re s > 0`, and Hecke's functional equation. It is `RH.CyclotomicStitch.FE.openai_continuation_four` with the field general. -/
theorem exists_continuation_erh_fe (K : Type) [Field K] [NumberField K] :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ g 1 ≠ 0 ∧ (∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta K s) ∧
      (∀ s : ℂ, 0 < s.re → g s = 0 → s.re = 1 / 2) ∧
      ∀ s : ℂ, (∀ n : ℤ, s ≠ n) → RH.CyclotomicStitch.FE.completedDedekind K g (1 - s) =
        RH.CyclotomicStitch.FE.completedDedekind K g s := by
  obtain ⟨g, hg, -⟩ := exists_continuation K
  refine ⟨g, hg.differentiable, fun h => ?_, hg.eq, fun s => hg.zero_re,
    completedDedekind_one_sub g hg.differentiable hg.eq⟩
  have := hg.zero_re (s := 1) (by simp) h
  norm_num at this

variable (K)

/-! ## The zeros of `ξ_K` -/

theorem gammaC_ne_zero_of_re_pos {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs) (Gammaℝ_ne_zero_of_re_pos (by simp; linarith))

/-- A zero of `ξ_K` with `Re s > 0` is on the line. -/
theorem xiK_zero_re_of_pos {s : ℂ} (hs : 0 < s.re) (h : xiK K s = 0) : s.re = 1 / 2 := by
  obtain ⟨g, hg, -⟩ := exists_continuation K
  have hs0 : s ≠ 0 := by rintro rfl; simp at hs
  have hR := Gammaℝ_ne_zero_of_re_pos hs
  have hC := gammaC_ne_zero_of_re_pos hs
  have hD : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => absDiscr_ne_zero K h.1
  rw [xiK_eq hg hR hC] at h
  have h1 := (mul_eq_zero.1 h).resolve_left hs0
  have h2 := (mul_eq_zero.1 h1).resolve_left hD
  have h3 := (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hR)
  exact hg.zero_re hs ((mul_eq_zero.1 h3).resolve_left (pow_ne_zero _ hC))

/-- **Every zero of `ξ_K` is on `Re s = ½`**: ERH and the functional equation. -/
theorem xiK_zero_re {s : ℂ} (h : xiK K s = 0) : s.re = 1 / 2 := by
  rcases lt_or_ge 0 s.re with hs | hs
  · exact xiK_zero_re_of_pos K hs h
  · have h' : xiK K (1 - s) = 0 := by rw [xiK_one_sub]; exact h
    have := xiK_zero_re_of_pos K (s := 1 - s) (by simp; linarith) h'
    simp at this
    linarith

theorem xiK_zero_ne : xiK K 0 ≠ 0 := fun h => by
  have := xiK_zero_re K h
  norm_num at this

/-! ## Order one -/

theorem one_le_absDiscr : 1 ≤ |(discr K : ℝ)| := by
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

theorem xiK_ordOne : OrdOne (xiK K) := by
  obtain ⟨g, hg, hgo⟩ := exists_continuation K
  have h0 : OrdOne Gammaℝ := by simpa using ordOne_gammaR (a := 0) le_rfl zero_le_one
  have h1 : OrdOne fun s => Gammaℝ (s + 1) := by simpa using ordOne_gammaR (a := 1) zero_le_one le_rfl
  have hC : OrdOne Gammaℂ := by simpa only [Gammaℝ_mul_Gammaℝ_add_one] using h0.mul h1
  obtain ⟨C, hC0, hb⟩ := ordOne_id.mul ((ordOne_cpow (one_le_absDiscr K)).mul
    ((h0.pow (nrRealPlaces K)).mul ((hC.pow (nrComplexPlaces K)).mul hgo)))
  refine ⟨C, hC0, fun s h1 h2 => ?_⟩
  have hs : 0 < s.re := by linarith
  rw [xiK_eq hg (Gammaℝ_ne_zero_of_re_pos hs) (gammaC_ne_zero_of_re_pos hs)]
  exact hb s h1 h2

/-- **`ξ_K` has order one**: `‖ξ_K(s)‖ ≤ exp(C ‖s‖ log ‖s‖)` for `‖s‖ ≥ 2`; the left half plane by the functional equation. -/
theorem xiK_growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, 2 ≤ ‖s‖ → ‖xiK K s‖ ≤ Real.exp (C * (‖s‖ * Real.log ‖s‖)) := by
  obtain ⟨C, hC, hb⟩ := xiK_ordOne K
  refine ⟨4 * C, by positivity, fun s hs => ?_⟩
  have hL := one_le_rlogr hs
  rcases le_or_gt (1 / 2) s.re with h | h
  · refine (hb s h hs).trans (Real.exp_le_exp.2 ?_)
    nlinarith
  · have hsq : ‖s‖ ^ 2 ≤ ‖1 - s‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
      simp
      nlinarith
    have hge : ‖s‖ ≤ ‖1 - s‖ := le_of_sq_le_sq hsq (norm_nonneg _)
    have hle : ‖1 - s‖ ≤ 2 * ‖s‖ := by
      have := norm_sub_le (1:ℂ) s
      rw [norm_one] at this
      linarith
    have hb' := hb (1 - s) (by simp; linarith) (hs.trans hge)
    rw [xiK_one_sub] at hb'
    refine hb'.trans (Real.exp_le_exp.2 ?_)
    have hl := half_le_log hs
    have hlog : Real.log ‖1 - s‖ ≤ 2 * Real.log ‖s‖ := by
      have e : Real.log ‖1 - s‖ ≤ Real.log (‖s‖ ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      rwa [Real.log_pow, Nat.cast_ofNat] at e
    have hlog0 : 0 ≤ Real.log ‖1 - s‖ := Real.log_nonneg (by linarith)
    have hm : ‖1 - s‖ * Real.log ‖1 - s‖ ≤ (2 * ‖s‖) * (2 * Real.log ‖s‖) :=
      mul_le_mul hle hlog hlog0 (by linarith)
    calc C * (‖1 - s‖ * Real.log ‖1 - s‖) ≤ C * ((2 * ‖s‖) * (2 * Real.log ‖s‖)) :=
          mul_le_mul_of_nonneg_left hm hC
      _ = _ := by ring

/-! ## `ZeroData` -/

/-- The normalised `Ξ_K = ξ_K/(2 ξ_K(0))`. -/
def XiN (s : ℂ) : ℂ := (2 * xiK K 0)⁻¹ * xiK K s

theorem XiN_eq_zero_iff (s : ℂ) : XiN K s = 0 ↔ xiK K s = 0 := by
  unfold XiN
  rw [mul_eq_zero, or_iff_right (inv_ne_zero (mul_ne_zero two_ne_zero (xiK_zero_ne K)))]

/-- **`Ξ_K` has the shape of `ξ`, for every number field `K`.** -/
theorem zeroData : ZeroData (XiN K) where
  differentiable := (xiK_differentiable K).const_mul _
  zero_eq := by
    unfold XiN
    have := xiK_zero_ne K
    field_simp
  one_sub := fun s => by unfold XiN; rw [xiK_one_sub]
  strip := fun s hs => by
    have := xiK_zero_re K ((XiN_eq_zero_iff K s).1 hs)
    constructor <;> linarith
  growth := by
    obtain ⟨C, hC, hb⟩ := xiK_growth K
    set D : ℝ := ‖(2 * xiK K 0)⁻¹‖ with hD
    have hD0 : 0 ≤ D := norm_nonneg _
    refine ⟨C + D + 1, by positivity, fun s hs => ?_⟩
    have hL := one_le_rlogr hs
    have hDe : D ≤ Real.exp ((D + 1) * (‖s‖ * Real.log ‖s‖)) := by
      have := Real.add_one_le_exp ((D + 1) * (‖s‖ * Real.log ‖s‖))
      nlinarith
    calc ‖XiN K s‖ = D * ‖xiK K s‖ := by unfold XiN; rw [norm_mul]
      _ ≤ Real.exp ((D + 1) * (‖s‖ * Real.log ‖s‖)) * Real.exp (C * (‖s‖ * Real.log ‖s‖)) :=
          mul_le_mul hDe (hb s hs) (norm_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp ((C + D + 1) * ‖s‖ * Real.log ‖s‖) := by rw [← Real.exp_add]; congr 1; ring

/-! ## The right line -/

/-- `Σ_n Λ_K(n) n^{−s} = −ζ_K′/ζ_K(s)` on `Re s > 1`, with the tree's `Λ_K`. -/
theorem tsum_vonMangoldtK {s : ℂ} (hs : 1 < s.re) :
    ∑' n : ℕ, ((RH.NFIdeals.vonMangoldtK K n : ℝ) : ℂ) * (n : ℂ) ^ (-s) = -logDeriv (dedekindZeta K) s := by
  have h := v648205.v481545.w870563 (K := K) hs
  rw [logDeriv_apply, ← neg_div, h]
  unfold LSeries
  refine tsum_congr fun n => ?_
  rw [vonMangoldtK_eq_port]
  have h0 : ((v648205.v481545.w253713 K 0 : ℝ) : ℂ) = 0 := by
    have h1 := v648205.v481545.w485372 (K := K) 0
    have h2 := v648205.v481545.w448728 (K := K) 0
    rw [ArithmeticFunction.map_zero, mul_zero] at h1
    exact_mod_cast le_antisymm h1 h2
  rw [LSeries.term_def₀ h0]

theorem absDiscr_cpow_eq_exp (z : ℂ) : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (z / 2) =
    Complex.exp (((Real.log |(discr K : ℝ)| / 2 : ℝ) : ℂ) * z) := by
  rw [cpow_def_of_ne_zero (absDiscr_ne_zero K), ← Complex.ofReal_log (absDiscr_pos K).le]
  congr 1
  push_cast
  ring

theorem logDeriv_gammaR_shift {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => Gammaℝ (z + 1)) s ∧
      logDeriv (fun z : ℂ => Gammaℝ (z + 1)) s = logDeriv Gammaℝ (s + 1) := by
  have hd := RH.FieldWeilLevels.ArchWeld.differentiableAt_Gammaℝ (s := s + 1) (by simp; linarith)
  refine ⟨hd.comp s (differentiableAt_id.add_const _), ?_⟩
  have h := logDeriv_comp (f := Gammaℝ) (g := fun z : ℂ => z + 1) (x := s) hd (differentiableAt_id.add_const _)
  rw [show (Gammaℝ ∘ fun z : ℂ => z + 1) = fun z => Gammaℝ (z + 1) from rfl] at h
  rw [h, deriv_add_const, deriv_id'', mul_one]

/-- **The right line of `Ξ_K`**: `A = r₁ + r₂`, `B = r₂`, `κ = ½ log|d_K|`, `d = [K : ℚ]`, `c = Λ_K`. -/
theorem fieldLine : FieldLine (XiN K) ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℝ) (nrComplexPlaces K : ℝ)
    (Real.log |(discr K : ℝ)| / 2) (Module.finrank ℚ K) (RH.NFIdeals.vonMangoldtK K) where
  A_pos := by
    have h1 := card_add_two_mul_card_eq_rank K
    have h2 : 0 < Module.finrank ℚ K := Module.finrank_pos
    have : 0 < nrRealPlaces K + nrComplexPlaces K := by omega
    exact_mod_cast this
  d_pos := by exact_mod_cast (Module.finrank_pos : 0 < Module.finrank ℚ K)
  c_bound := fun n => by
    rw [abs_of_nonneg (RH.NFIdeals.vonMangoldtK_nonneg K n), vonMangoldtK_eq_port]
    exact v648205.v481545.w485372 n
  split := fun s hs => by
    have hs0 : 0 < s.re := by linarith
    have hsne : s ≠ 0 := by rintro rfl; simp at hs0
    have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 (by rintro rfl; simp at hs)
    have hR := Gammaℝ_ne_zero_of_re_pos hs0
    have hR1 : Gammaℝ (s + 1) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    have hRd := RH.FieldWeilLevels.ArchWeld.differentiableAt_Gammaℝ hs0
    obtain ⟨hR1d, hR1l⟩ := logDeriv_gammaR_shift hs0
    have hζ := v648205.v481545.w404835 (K := K) hs
    have hζd := v648205.v481545.w721142 (K := K) hs
    set κ : ℂ := ((Real.log |(discr K : ℝ)| / 2 : ℝ) : ℂ) with hκ
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have heq : XiN K =ᶠ[nhds s] fun z => (2 * xiK K 0)⁻¹ * (z * ((z - 1) * (Complex.exp (κ * z) *
        (Gammaℝ z ^ (nrRealPlaces K + nrComplexPlaces K) *
          (Gammaℝ (z + 1) ^ nrComplexPlaces K * dedekindZeta K z))))) := by
      filter_upwards [hopen.mem_nhds hs] with z hz
      unfold XiN
      rw [xiK_eq_of_one_lt K z hz, absDiscr_cpow_eq_exp, ← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add]
      ring
    have hRp := pow_ne_zero (nrRealPlaces K + nrComplexPlaces K) hR
    have hR1p := pow_ne_zero (nrComplexPlaces K) hR1
    have hE := Complex.exp_ne_zero (κ * s)
    have hEd : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (κ * z)) s := by fun_prop
    have d5 : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1) ^ nrComplexPlaces K * dedekindZeta K z) s :=
      (hR1d.pow _).mul hζd
    have d4 : DifferentiableAt ℂ (fun z => Gammaℝ z ^ (nrRealPlaces K + nrComplexPlaces K) *
        (Gammaℝ (z + 1) ^ nrComplexPlaces K * dedekindZeta K z)) s := (hRd.pow _).mul d5
    have d3 : DifferentiableAt ℂ (fun z => Complex.exp (κ * z) *
        (Gammaℝ z ^ (nrRealPlaces K + nrComplexPlaces K) *
          (Gammaℝ (z + 1) ^ nrComplexPlaces K * dedekindZeta K z))) s := hEd.mul d4
    have d2 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const 1
    have n5 := mul_ne_zero hR1p hζ
    have n4 := mul_ne_zero hRp n5
    have n3 := mul_ne_zero hE n4
    have l2 : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'']
    rw [RH.FieldWeilLevels.LChi.logDeriv_eventuallyEq heq,
      logDeriv_const_mul s _ (inv_ne_zero (mul_ne_zero two_ne_zero (xiK_zero_ne K))),
      logDeriv_mul (f := fun z : ℂ => z) (g := fun z => (z - 1) * (Complex.exp (κ * z) * (Gammaℝ z ^ (nrRealPlaces K + nrComplexPlaces K) *
          (Gammaℝ (z + 1) ^ nrComplexPlaces K * dedekindZeta K z)))) s hsne (mul_ne_zero hs1 n3)
        differentiableAt_id (d2.mul d3),
      logDeriv_mul (f := fun z : ℂ => z - 1) (g := fun z => Complex.exp (κ * z) * (Gammaℝ z ^ (nrRealPlaces K + nrComplexPlaces K) *
          (Gammaℝ (z + 1) ^ nrComplexPlaces K * dedekindZeta K z))) s hs1 n3 d2 d3,
      logDeriv_mul (f := fun z : ℂ => Complex.exp (κ * z)) (g := fun z => Gammaℝ z ^ (nrRealPlaces K + nrComplexPlaces K) *
          (Gammaℝ (z + 1) ^ nrComplexPlaces K * dedekindZeta K z)) s hE n4 hEd d4,
      logDeriv_mul (f := fun z : ℂ => Gammaℝ z ^ (nrRealPlaces K + nrComplexPlaces K))
        (g := fun z => Gammaℝ (z + 1) ^ nrComplexPlaces K * dedekindZeta K z) s hRp n5 (hRd.pow _) d5,
      logDeriv_mul (f := fun z : ℂ => Gammaℝ (z + 1) ^ nrComplexPlaces K) (g := dedekindZeta K) s hR1p hζ
        (hR1d.pow _) hζd,
      logDeriv_id', l2, logDeriv_exp_mul, logDeriv_fun_pow hRd, logDeriv_fun_pow hR1d, hR1l,
      tsum_vonMangoldtK K hs]
    push_cast
    ring

/-! ## The Weil form of `ζ_K` -/

/-- **The Weil form of `ζ_K` at level `x`**:
`2 M₀(g)² + (1/π) ∫₀^∞ ĝ(τ)² (log|d_K| + (r₁ + r₂) k(τ) + r₂ k_odd(τ)) dτ − 2 Σ_{n ≤ x} Λ_K(n) n^{−½} A_g(log n)`. -/
def weilFormField (x : ℝ) (g : ℝ → ℝ) : ℝ :=
  2 * poleMoment g ^ 2
    + (1 / Real.pi) * (∫ τ in Set.Ioi (0:ℝ), cosTransform g τ ^ 2
        * (Real.log |(discr K : ℝ)| + (nrRealPlaces K + nrComplexPlaces K) * archKernel τ
          + nrComplexPlaces K * RH.LPMargin.archOdd τ))
    - 2 * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, RH.NFIdeals.vonMangoldtK K n / Real.sqrt (n : ℝ) * autocorr g (Real.log (n : ℝ))

theorem weilFormField_eq (x : ℝ) (g : ℝ → ℝ) :
    weilFormField K x g = weilFormF ((nrRealPlaces K + nrComplexPlaces K : ℕ) : ℝ) (nrComplexPlaces K : ℝ)
      (Real.log |(discr K : ℝ)| / 2) (RH.NFIdeals.vonMangoldtK K) x g := by
  unfold weilFormField weilFormF RH.FieldWeilLevels.Formula.combC
  push_cast
  simp only [mul_div_cancel₀ _ (two_ne_zero' ℝ)]

/-- **The explicit formula of `ζ_K` on windows, for every number field `K`**: `W_K(g) = Σ_ρ m_ρ Re Z_g(ρ)` over the zeros of
`ξ_K` with multiplicity, absolutely convergent. -/
theorem explicit_formula_field (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) :
    letI := zeroData K
    Summable (fun ρ : XiZeros (XiN K) => (xiDivisor (XiN K) ρ.val : ℝ) * (zeroTransform g ρ.val).re) ∧
    weilFormField K x g = ∑' ρ : XiZeros (XiN K), (xiDivisor (XiN K) ρ.val : ℝ) * (zeroTransform g ρ.val).re := by
  let _ := zeroData K
  rw [weilFormField_eq]
  exact Formula.explicit_formula (fieldLine K) x hx g hg

/-- **Weil positivity at every level for every number field**: `W_K(g) ≥ 0` for every window `g` at every level `x > 1`, by
ERH for `ζ_K`. -/
theorem weil_nonneg_field (x : ℝ) (hx : 1 < x) (g : ℝ → ℝ) (hg : IsWindow x g) : 0 ≤ weilFormField K x g := by
  let _ := zeroData K
  rw [weilFormField_eq]
  exact Formula.weil_nonneg_of_line (fieldLine K) (fun ρ h => xiK_zero_re K ((XiN_eq_zero_iff K ρ).1 h)) x hx g hg

end Field

end RH.InputJoins.DedekindFE

#print axioms v648205.w931557
#print axioms v648205.v481545.w870563
#print axioms v648205.v481545.w485372
#print axioms RH.AlpogePortErh.erh
#print axioms RH.InputJoins.DedekindFE.vonMangoldtK_eq_port
#print axioms RH.InputJoins.DedekindFE.exists_continuation_erh_fe
#print axioms RH.InputJoins.DedekindFE.zeroData
#print axioms RH.InputJoins.DedekindFE.fieldLine
#print axioms RH.InputJoins.DedekindFE.explicit_formula_field
#print axioms RH.InputJoins.DedekindFE.weil_nonneg_field
