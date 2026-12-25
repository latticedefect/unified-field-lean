import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Gibbs' inequality and `dQ = T dS` for a list of levels

**This file is general**: it holds for any list of levels `e_0 = 0 ≤ e_k` with `∑ e^{−t e_k} < ∞` for every `t > 0` (`Levels`), that is for any operator with discrete spectrum and
finite partition function. Nothing here is about the table or about gravity. `GibbsLattice.lean` applies it to the levels of the lattice.

`gZ e t = ∑ e^{−t e_k}`, `gW e t k = e^{−t e_k}/gZ`, `gQ e t = ∑ e_k gW`, `ent p = ∑ −p_k log p_k`, `gVar` the variance of the levels in the thermal weights.

* **`gibbs_le`**, **`gibbs_eq_iff`**: for every law `p` with mean level `q` and every `t > 0`: the entropy converges, `ent p ≤ t q + log gZ(t)`, with equality exactly for `p = gW e t`.
* **`hasDerivAt_log_gZ`**: `(log gZ)' = −gQ`. **`hasDerivAt_gQ`**: `gQ' = −gVar`. **`hasDerivAt_gS`**: `(ent gW)' = t · gQ'`, which is `dQ = T dS` with `T = 1/t`.
* **`gQ_strictAnti`**: the heat falls strictly with `t` if `e_1 > 0`. **`existsUnique_temperature`**: each `q > 0` is the heat at exactly one `t > 0`.
  **`ent_le_thermal`**: at a given heat the thermal law has the largest entropy, and it alone.
* **`binEntropy_le_ent`**: the entropy of a law is at least the two-outcome entropy of `1 − p_0`.

In the tree already for finite lists: `RH.GapSurvival.gibbs`, `partition`, `gibbs_vacuum` (`Vendor/Whole/Dec14/GapSurvival/GapSurvival.lean`) and
`OAI.NumberTheory.RankCircuits.Leaf.Prob.entropy_le_cross` (`Ports/OpenaiErh`); the infinite list is new here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit.Gibbs

open Real Filter Set

open scoped Topology

/-- A list of levels above the lowest one, `e_0 = 0`, with a finite partition function at every `t > 0`. -/
structure Levels (e : ℕ → ℝ) : Prop where
  zero : e 0 = 0
  nonneg : ∀ k, 0 ≤ e k
  summable : ∀ t, 0 < t → Summable fun k => exp (-(t * e k))

/-- The partition function. -/
def gZ (e : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k, exp (-(t * e k))

/-- The thermal weights. -/
def gW (e : ℕ → ℝ) (t : ℝ) (k : ℕ) : ℝ := exp (-(t * e k)) / gZ e t

/-- The heat of the thermal weights. -/
def gQ (e : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k, e k * gW e t k

/-- The variance of the levels in the thermal weights. -/
def gVar (e : ℕ → ℝ) (t : ℝ) : ℝ := ∑' k, (e k - gQ e t) ^ 2 * gW e t k

/-- The entropy of a list of probabilities. -/
def ent (p : ℕ → ℝ) : ℝ := ∑' k, negMulLog (p k)

/-! ## 1. One term -/

theorem term_le {p g : ℝ} (hp : 0 ≤ p) (hg : 0 < g) : negMulLog p + p * log g ≤ g - p := by
  rcases hp.eq_or_lt with rfl | h
  · simp [hg.le]
  · have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hg h)) h.le
    rw [log_div hg.ne' h.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at h1
    rw [negMulLog]; linarith

theorem term_lt {p g : ℝ} (hp : 0 ≤ p) (hg : 0 < g) (hne : p ≠ g) : negMulLog p + p * log g < g - p := by
  rcases hp.eq_or_lt with rfl | h
  · simp [hg]
  · have h1 := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (div_pos hg h) (fun h2 => hne ((div_eq_one_iff_eq h.ne').1 h2).symm)) h
    rw [log_div hg.ne' h.ne', mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at h1
    rw [negMulLog]; linarith

/-! ## 2. The thermal weights -/

section

variable {e : ℕ → ℝ} (he : Levels e) {t : ℝ} (ht : 0 < t)
include he ht

theorem hasSum_gZ : HasSum (fun k => exp (-(t * e k))) (gZ e t) := (he.summable t ht).hasSum

theorem one_le_gZ : 1 ≤ gZ e t := by
  have h := (he.summable t ht).le_tsum 0 fun k _ => (exp_pos _).le
  rwa [he.zero, mul_zero, neg_zero, exp_zero] at h

theorem gZ_pos : 0 < gZ e t := one_pos.trans_le (one_le_gZ he ht)

theorem log_gZ_nonneg : 0 ≤ log (gZ e t) := log_nonneg (one_le_gZ he ht)

theorem gW_pos (k : ℕ) : 0 < gW e t k := div_pos (exp_pos _) (gZ_pos he ht)

theorem hasSum_gW : HasSum (gW e t) 1 := by
  have h := (hasSum_gZ he ht).div_const (gZ e t)
  rwa [div_self (gZ_pos he ht).ne'] at h

theorem gW_zero : gW e t 0 = 1 / gZ e t := by rw [gW, he.zero, mul_zero, neg_zero, exp_zero]

theorem log_gW (k : ℕ) : log (gW e t k) = -(t * e k) - log (gZ e t) := by
  rw [gW, log_div (exp_pos _).ne' (gZ_pos he ht).ne', log_exp]

theorem summable_mom1 : Summable fun k => e k * exp (-(t * e k)) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (he.nonneg k) (exp_pos _).le) (fun k => ?_) ((he.summable (t / 2) (half_pos ht)).mul_left (2 / t))
  have h1 := add_one_le_exp (t / 2 * e k)
  have h2 : exp (-(t / 2 * e k)) = exp (t / 2 * e k) * exp (-(t * e k)) := by rw [← exp_add]; congr 1; ring
  have h3 : e k ≤ 2 / t * exp (t / 2 * e k) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]; linarith
  rw [h2, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h3 (exp_pos _).le

theorem summable_mom2 : Summable fun k => e k ^ 2 * exp (-(t * e k)) := by
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (sq_nonneg _) (exp_pos _).le) (fun k => ?_) ((summable_mom1 he (half_pos ht)).mul_left (2 / t))
  have h1 := add_one_le_exp (t / 2 * e k)
  have h2 : exp (-(t / 2 * e k)) = exp (t / 2 * e k) * exp (-(t * e k)) := by rw [← exp_add]; congr 1; ring
  have h3 : e k ≤ 2 / t * exp (t / 2 * e k) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ht]; linarith
  have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (he.nonneg k)) (exp_pos (-(t * e k))).le
  rw [h2]
  calc _ = e k * e k * exp (-(t * e k)) := by ring
    _ ≤ _ := h4
    _ = _ := by ring

theorem hasSum_gQ : HasSum (fun k => e k * gW e t k) (gQ e t) :=
  (((summable_mom1 he ht).div_const (gZ e t)).congr fun k => by rw [gW, mul_div_assoc]).hasSum

theorem gQ_nonneg : 0 ≤ gQ e t := (hasSum_gQ he ht).nonneg fun k => mul_nonneg (he.nonneg k) (gW_pos he ht k).le

theorem gQ_eq : gQ e t = (∑' k, e k * exp (-(t * e k))) / gZ e t := by
  rw [gQ, ← tsum_div_const]; exact tsum_congr fun k => by rw [gW, mul_div_assoc]

/-! ## 3. Gibbs' inequality -/

/-- **Gibbs' inequality**: the entropy of a law with mean level `q` converges and is at most `t q + log Z(t)`, for every `t > 0`. -/
theorem gibbs_le {p : ℕ → ℝ} {q : ℝ} (hp : ∀ k, 0 ≤ p k) (h1 : HasSum p 1) (hq : HasSum (fun k => e k * p k) q) :
    Summable (fun k => negMulLog (p k)) ∧ ent p ≤ t * q + log (gZ e t) := by
  have hs : HasSum (fun k => gW e t k - p k + (t * (e k * p k) + p k * log (gZ e t))) (1 - 1 + (t * q + 1 * log (gZ e t))) :=
    ((hasSum_gW he ht).sub h1).add ((hq.mul_left t).add (h1.mul_right _))
  have hle : ∀ k, negMulLog (p k) ≤ gW e t k - p k + (t * (e k * p k) + p k * log (gZ e t)) := fun k => by
    have := term_le (hp k) (gW_pos he ht k)
    rw [log_gW he ht] at this
    linarith
  have h0 : ∀ k, 0 ≤ negMulLog (p k) := fun k => negMulLog_nonneg (hp k) (le_hasSum h1 k fun j _ => hp j)
  have hsum : Summable (fun k => negMulLog (p k)) := Summable.of_nonneg_of_le h0 hle hs.summable
  refine ⟨hsum, ?_⟩
  have := hasSum_le hle hsum.hasSum hs
  rw [ent]; linarith

/-- **The equality case**: exactly the thermal weights. -/
theorem gibbs_eq_iff {p : ℕ → ℝ} {q : ℝ} (hp : ∀ k, 0 ≤ p k) (h1 : HasSum p 1) (hq : HasSum (fun k => e k * p k) q) :
    ent p = t * q + log (gZ e t) ↔ ∀ k, p k = gW e t k := by
  have hs : HasSum (fun k => gW e t k - p k + (t * (e k * p k) + p k * log (gZ e t))) (1 - 1 + (t * q + 1 * log (gZ e t))) :=
    ((hasSum_gW he ht).sub h1).add ((hq.mul_left t).add (h1.mul_right _))
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    obtain ⟨k, hk⟩ := hcon
    have hlt : negMulLog (p k) < gW e t k - p k + (t * (e k * p k) + p k * log (gZ e t)) := by
      have := term_lt (hp k) (gW_pos he ht k) hk
      rw [log_gW he ht] at this
      linarith
    have hle : ∀ k, negMulLog (p k) ≤ gW e t k - p k + (t * (e k * p k) + p k * log (gZ e t)) := fun k => by
      have := term_le (hp k) (gW_pos he ht k)
      rw [log_gW he ht] at this
      linarith
    have := hasSum_lt hle hlt (gibbs_le he ht hp h1 hq).1.hasSum hs
    rw [ent] at h
    linarith
  · intro h
    have e1 : ∀ k, negMulLog (p k) = gW e t k - p k + (t * (e k * p k) + p k * log (gZ e t)) := fun k => by
      rw [negMulLog, h k, log_gW he ht]; ring
    rw [ent, tsum_congr e1, hs.tsum_eq]; ring

/-- The entropy of the thermal weights is `t Q + log Z`. -/
theorem ent_gW : ent (gW e t) = t * gQ e t + log (gZ e t) :=
  (gibbs_eq_iff he ht (fun k => (gW_pos he ht k).le) (hasSum_gW he ht) (hasSum_gQ he ht)).2 fun _ => rfl

/-! ## 4. The derivatives in `t` -/

theorem hasDerivAt_gZ : HasDerivAt (gZ e) (-∑' k, e k * exp (-(t * e k))) t := by
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun k t => exp (-(t * e k))) (g' := fun k t => -(e k * exp (-(t * e k))))
    (summable_mom1 he (half_pos ht)) isOpen_Ioi isPreconnected_Ioi (t := Ioi (t / 2)) (y₀ := t) (y := t) (fun k s _ => by
      have := (((hasDerivAt_id s).mul_const (e k)).neg).exp
      simpa [mul_comm] using this) (fun k s hs => by
      rw [norm_neg, norm_of_nonneg (mul_nonneg (he.nonneg k) (exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (le_of_lt hs) (he.nonneg k)))) (he.nonneg k))
    (by simpa using ht) (he.summable t ht) (by simpa using ht)
  rw [tsum_neg] at h
  exact h

theorem hasDerivAt_mom1 : HasDerivAt (fun t => ∑' k, e k * exp (-(t * e k))) (-∑' k, e k ^ 2 * exp (-(t * e k))) t := by
  have h := hasDerivAt_tsum_of_isPreconnected (g := fun k t => e k * exp (-(t * e k))) (g' := fun k t => -(e k ^ 2 * exp (-(t * e k))))
    (summable_mom2 he (half_pos ht)) isOpen_Ioi isPreconnected_Ioi (t := Ioi (t / 2)) (y₀ := t) (y := t) (fun k s _ => by
      have := ((((hasDerivAt_id s).mul_const (e k)).neg).exp).const_mul (e k)
      refine this.congr_deriv ?_
      simp only [Pi.neg_apply, id, one_mul]; ring) (fun k s hs => by
      rw [norm_neg, norm_of_nonneg (mul_nonneg (sq_nonneg _) (exp_pos _).le)]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (le_of_lt hs) (he.nonneg k)))) (sq_nonneg _))
    (by simpa using ht) (summable_mom1 he ht) (by simpa using ht)
  rw [tsum_neg] at h
  exact h

/-- **The heat is minus the derivative of the logarithm of the partition function.** -/
theorem hasDerivAt_log_gZ : HasDerivAt (fun t => log (gZ e t)) (-gQ e t) t := by
  refine ((hasDerivAt_gZ he ht).log (gZ_pos he ht).ne').congr_deriv ?_
  rw [gQ_eq he ht, neg_div]

theorem gVar_eq : gVar e t = (∑' k, e k ^ 2 * exp (-(t * e k))) / gZ e t - gQ e t ^ 2 := by
  have h2 : HasSum (fun k => e k ^ 2 * gW e t k) ((∑' k, e k ^ 2 * exp (-(t * e k))) / gZ e t) :=
    ((summable_mom2 he ht).hasSum.div_const (gZ e t)).congr_fun fun k => by rw [gW, mul_div_assoc]
  have h := (h2.sub ((hasSum_gQ he ht).mul_left (2 * gQ e t))).add ((hasSum_gW he ht).mul_left (gQ e t ^ 2))
  rw [gVar, (h.congr_fun fun k => by ring : HasSum (fun k => (e k - gQ e t) ^ 2 * gW e t k) _).tsum_eq]
  ring

/-- **The heat falls at the rate of the variance of the levels.** -/
theorem hasDerivAt_gQ : HasDerivAt (gQ e) (-gVar e t) t := by
  have h := (hasDerivAt_mom1 he ht).div (hasDerivAt_gZ he ht) (gZ_pos he ht).ne'
  have hev : gQ e =ᶠ[𝓝 t] fun t => (∑' k, e k * exp (-(t * e k))) / gZ e t := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using gQ_eq he hs
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [gVar_eq he ht, gQ_eq he ht]
  have := (gZ_pos he ht).ne'
  generalize (∑' k, e k ^ 2 * exp (-(t * e k))) = a
  generalize (∑' k, e k * exp (-(t * e k))) = b
  field_simp
  ring

/-- **`dQ = T dS`**: along the thermal weights the entropy changes by `t` times the change of the heat. -/
theorem hasDerivAt_gS : HasDerivAt (fun t => ent (gW e t)) (t * -gVar e t) t := by
  have h := ((hasDerivAt_id t).mul (hasDerivAt_gQ he ht)).add (hasDerivAt_log_gZ he ht)
  have hev : (fun t => ent (gW e t)) =ᶠ[𝓝 t] fun t => t * gQ e t + log (gZ e t) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using ent_gW he hs
  refine (h.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [id]; ring

/-! ## 5. One temperature for each heat -/

theorem gW_inj (h1 : 0 < e 1) {s : ℝ} (hs : 0 < s) (h : ∀ k, gW e t k = gW e s k) : t = s := by
  have h0 := h 0
  rw [gW_zero he ht, gW_zero he hs, one_div, one_div, inv_inj] at h0
  have h2 := h 1
  rw [gW, gW, h0, div_left_inj' (gZ_pos he hs).ne'] at h2
  have h3 := exp_injective h2
  exact mul_right_cancel₀ h1.ne' (neg_injective h3)

omit ht in
/-- **The heat falls strictly with `t`**, that is it grows strictly with the temperature, when there are two levels. -/
theorem gQ_strictAnti (h1 : 0 < e 1) : StrictAntiOn (gQ e) (Ioi 0) := fun a ha b hb hab => by
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → x ≠ y → ent (gW e x) < y * gQ e x + log (gZ e y) := fun {x y} hx hy hxy => by
    have p0 := fun k => (gW_pos he hx k).le
    refine lt_of_le_of_ne (gibbs_le he hy p0 (hasSum_gW he hx) (hasSum_gQ he hx)).2 fun h => ?_
    exact hxy (gW_inj he hx h1 hy ((gibbs_eq_iff he hy p0 (hasSum_gW he hx) (hasSum_gQ he hx)).1 h))
  have k1 := key ha hb hab.ne
  have k2 := key hb ha hab.ne'
  rw [ent_gW he ha] at k1
  rw [ent_gW he hb] at k2
  by_contra hcon
  push Not at hcon
  nlinarith

theorem gVar_pos (h1 : 0 < e 1) : 0 < gVar e t := by
  have h2 : HasSum (fun k => (e k - gQ e t) ^ 2 * gW e t k) (gVar e t) := by
    have a : Summable fun k => e k ^ 2 * gW e t k := ((summable_mom2 he ht).div_const (gZ e t)).congr fun k => by rw [gW, mul_div_assoc]
    exact (((a.sub ((hasSum_gQ he ht).summable.mul_left (2 * gQ e t))).add ((hasSum_gW he ht).summable.mul_left (gQ e t ^ 2))).congr fun k => by
      ring).hasSum
  have hn : ∀ k, 0 ≤ (e k - gQ e t) ^ 2 * gW e t k := fun k => mul_nonneg (sq_nonneg _) (gW_pos he ht k).le
  have hx : ∃ k, e k ≠ gQ e t := by
    by_contra hcon
    push Not at hcon
    have := (hcon 1).trans (hcon 0).symm
    rw [he.zero] at this
    exact h1.ne' this
  obtain ⟨k, hk⟩ := hx
  exact (mul_pos (pow_pos (abs_pos.2 (sub_ne_zero.2 hk)) 2 |>.trans_eq (sq_abs _)) (gW_pos he ht k)).trans_le (le_hasSum h2 k fun j _ => hn j)

omit ht in
/-- The heat of the thermal weights is not bounded as `t → 0`. -/
theorem exists_heat_gt (q : ℝ) : ∃ s, 0 < s ∧ q < gQ e s := by
  by_contra hcon
  push Not at hcon
  have hq : 0 ≤ q := (gQ_nonneg he one_pos).trans (hcon 1 one_pos)
  set B := exp (q + log (gZ e 1)) with hB
  have hb : ∀ s, 0 < s → s ≤ 1 → gZ e s ≤ B := fun s hs h1 => by
    have h2 := (gibbs_le he one_pos (fun k => (gW_pos he hs k).le) (hasSum_gW he hs) (hasSum_gQ he hs)).2
    rw [ent_gW he hs] at h2
    rw [hB, ← log_le_iff_le_exp (gZ_pos he hs)]
    nlinarith [hcon s hs, gQ_nonneg he hs]
  obtain ⟨m, hm⟩ := exists_nat_gt B
  have hlim : Tendsto (fun s : ℝ => ∑ k ∈ Finset.range m, exp (-(s * e k))) (𝓝[>] 0) (𝓝 m) := by
    have hc : Continuous fun s : ℝ => ∑ k ∈ Finset.range m, exp (-(s * e k)) := by fun_prop
    have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  refine absurd (le_of_tendsto hlim ?_) (not_le.2 hm)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with s hs h1
  exact ((he.summable s hs).sum_le_tsum _ fun k _ => (exp_pos _).le).trans (hb s hs h1)

omit ht in
/-- The heat at `t ≥ 2` is at most `2 log Z(1)/t`. -/
theorem gQ_le {s : ℝ} (hs : 2 ≤ s) : gQ e s ≤ 2 * log (gZ e 1) / s := by
  have hs0 : 0 < s := by linarith
  have h2 := (gibbs_le he (half_pos hs0) (fun k => (gW_pos he hs0 k).le) (hasSum_gW he hs0) (hasSum_gQ he hs0)).2
  rw [ent_gW he hs0] at h2
  have h3 : gZ e (s / 2) ≤ gZ e 1 := (he.summable _ (half_pos hs0)).tsum_le_tsum (fun k =>
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (he.nonneg k)))) (he.summable 1 one_pos)
  have h4 := log_le_log (gZ_pos he (half_pos hs0)) h3
  have h5 := log_gZ_nonneg he hs0
  rw [le_div_iff₀ hs0]
  linarith

omit ht in
/-- **The temperature of a heat**: every `q > 0` is the heat of the thermal weights at exactly one `t > 0`. -/
theorem existsUnique_temperature (h1 : 0 < e 1) {q : ℝ} (hq : 0 < q) : ∃! s, 0 < s ∧ gQ e s = q := by
  obtain ⟨a, ha, haq⟩ := exists_heat_gt he q
  set b := max 2 (2 * log (gZ e 1) / q + 1) with hb
  have hb2 : 2 ≤ b := le_max_left _ _
  have hb0 : 0 < b := by linarith
  have hbq : gQ e b < q := by
    refine (gQ_le he hb2).trans_lt ?_
    rw [div_lt_iff₀ hb0]
    have h2 : 2 * log (gZ e 1) / q < b := (lt_add_one _).trans_le (le_max_right _ _)
    rw [div_lt_iff₀ hq] at h2
    linarith
  have hanti := gQ_strictAnti he h1
  have hab : a ≤ b := by
    by_contra h
    push Not at h
    linarith [hanti (show b ∈ Ioi 0 from hb0) (show a ∈ Ioi 0 from ha) h]
  have hc : ContinuousOn (gQ e) (Icc a b) := fun s hs => (hasDerivAt_gQ he (ha.trans_le hs.1)).continuousAt.continuousWithinAt
  obtain ⟨s, hs, hsq⟩ := intermediate_value_Icc' hab hc ⟨hbq.le, haq.le⟩
  exact ⟨s, ⟨ha.trans_le hs.1, hsq⟩, fun s' h => hanti.injOn h.1 (ha.trans_le hs.1) (h.2.trans hsq.symm)⟩

/-- **At a given heat the thermal law has the largest entropy**, and no other law has it. -/
theorem ent_le_thermal {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (h1 : HasSum p 1) (hq : HasSum (fun k => e k * p k) (gQ e t)) :
    ent p ≤ ent (gW e t) ∧ (ent p = ent (gW e t) ↔ ∀ k, p k = gW e t k) := by
  rw [ent_gW he ht]
  exact ⟨(gibbs_le he ht hp h1 hq).2, gibbs_eq_iff he ht hp h1 hq⟩

end

/-! ## 6. The entropy and the probability of leaving the lowest level -/

/-- **The entropy of a law is at least the two-outcome entropy of having left the level `0`.** -/
theorem binEntropy_le_ent {p : ℕ → ℝ} (hp : ∀ k, 0 ≤ p k) (h1 : HasSum p 1) (hs : Summable fun k => negMulLog (p k)) :
    binEntropy (1 - p 0) ≤ ent p := by
  have h2 : HasSum (fun k => p (k + 1)) (1 - p 0) := by
    have := (hasSum_nat_add_iff' (f := p) 1).2 h1
    rwa [Finset.range_one, Finset.sum_singleton] at this
  have h3 : ent p = negMulLog (p 0) + ∑' k, negMulLog (p (k + 1)) := hs.tsum_eq_zero_add
  have h4 : negMulLog (1 - p 0) ≤ ∑' k, negMulLog (p (k + 1)) := by
    have h5 : HasSum (fun k => -(p (k + 1) * log (1 - p 0))) (-((1 - p 0) * log (1 - p 0))) := (h2.mul_right _).neg
    have h6 : Summable fun k => negMulLog (p (k + 1)) := (summable_nat_add_iff 1).2 hs
    have h7 := hasSum_le (fun k => ?_) h5 h6.hasSum
    · rw [negMulLog, neg_mul]; exact h7
    · rcases (hp (k + 1)).eq_or_lt with h | h
      · rw [← h]; simp
      · have h8 : p (k + 1) ≤ 1 - p 0 := le_hasSum h2 k fun j _ => hp (j + 1)
        rw [negMulLog, neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (log_le_log h h8) h.le)
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, h3, sub_sub_cancel]
  linarith

end RH.GravityLaw.RootIILimit.Gibbs

#print axioms RH.GravityLaw.RootIILimit.Gibbs.gibbs_le
#print axioms RH.GravityLaw.RootIILimit.Gibbs.gibbs_eq_iff
#print axioms RH.GravityLaw.RootIILimit.Gibbs.hasDerivAt_log_gZ
#print axioms RH.GravityLaw.RootIILimit.Gibbs.hasDerivAt_gS
#print axioms RH.GravityLaw.RootIILimit.Gibbs.gQ_strictAnti
#print axioms RH.GravityLaw.RootIILimit.Gibbs.existsUnique_temperature
#print axioms RH.GravityLaw.RootIILimit.Gibbs.ent_le_thermal
#print axioms RH.GravityLaw.RootIILimit.Gibbs.binEntropy_le_ent
