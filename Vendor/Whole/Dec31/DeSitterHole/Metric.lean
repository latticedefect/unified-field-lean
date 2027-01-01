import Vendor.Whole.Dec24.GravityLaw.AdsHole.Surface

/-!
# The hole with a cosmological constant of either sign, in every dimension

Tom, 2026-12-31: "I like his structure of breaking down physics so its good to go through his stuff and link"; "Hole with Λ > 0". The box is Kottler's solution in emad-ii/physics (`Derivations/Gravity.lean`, four dimensions).

**What the tree had**, used by name: the static metric `stat ε k F` for any function `F` and its Ricci tensor (`RH.GravityLaw.AdsHole.ricci_stat`, `coef_zero`, `coef_one`, `coef_ss`), and the anti-de Sitter hole `hole`, `F = k − μ/rⁿ + r²/L²`. De Sitter space without a mass is
`RH.GravityLaw.Friedmann.deSitter_flat_isEinstein`. Here `1/L²` becomes a number `−c` of either sign.

* `lapseC n k μ c r = k − μ/rⁿ − c r²`. **`isEinstein_hole`**: `−F dt² + dr²/F + r² dΣ²` has `R_ab = (d − 1) c g_ab` in the dimension `d = n + 3`, for a horizon of any curvature `k`. **`einsteinEquation_hole`**: `Λ = (d − 1)(d − 2) c/2`. `isEinstein_four`: in four dimensions, with
  `F = 1 − 2M/r − H² r²`, `R_ab = 3H² g_ab`.
* `ads_is_case`: `c = −1/L²` is the anti-de Sitter hole.
* `isLorentzianAt_hole`, `domain_nonempty`.
* **`lapse_forced`**: no other function does it: a static metric of this form with this Einstein constant has `F = k − μ/rⁿ − c r²` for one number `μ`.

**Triviality check.** It is `AdsHole/Einstein.lean` with a sign set free; the curvature was computed there. What is new in the tree is the metric for `c > 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DeSitterHole

open scoped Topology
open Filter Matrix RH.GravityLaw RH.GravityLaw.Calculus RH.GravityLaw.AdsHole

variable {n : ℕ}

/-- `k − μ/rⁿ − c r²`. -/
def lapseC (n : ℕ) (k μ c r : ℝ) : ℝ := k - μ / r ^ n - c * r ^ 2

theorem hasDerivAt_lapseC (k μ c : ℝ) {r : ℝ} (hr : r ≠ 0) : HasDerivAt (lapseC n k μ c) (n * μ / r ^ (n + 1) - 2 * c * r) r := by
  have h := (((hasDerivAt_inv_pow n hr).const_mul μ).const_sub k).fun_sub ((hasDerivAt_pow 2 r).const_mul c)
  have e : lapseC n k μ c = fun r => k - μ * (1 / r ^ n) - c * r ^ 2 := by funext r; unfold lapseC; ring
  rw [e]
  refine h.congr_deriv ?_
  norm_num
  ring

theorem deriv_lapseC (k μ c : ℝ) {r : ℝ} (hr : r ≠ 0) : deriv (lapseC n k μ c) r = n * μ / r ^ (n + 1) - 2 * c * r := (hasDerivAt_lapseC k μ c hr).deriv

theorem deriv2_lapseC (k μ c : ℝ) {r : ℝ} (hr : r ≠ 0) : deriv (deriv (lapseC n k μ c)) r = -(n * (n + 1) * μ / r ^ (n + 2)) - 2 * c := by
  have hev : deriv (lapseC n k μ c) =ᶠ[𝓝 r] fun r => n * μ * (1 / r ^ (n + 1)) - 2 * c * r := by
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx
    rw [deriv_lapseC k μ c hx]; ring
  rw [hev.deriv_eq, (((hasDerivAt_inv_pow (n + 1) hr).const_mul (n * μ)).fun_sub ((hasDerivAt_id' r).const_mul (2 * c))).deriv]
  push_cast
  ring

theorem contDiffAt_lapseC (k μ c : ℝ) {r : ℝ} (hr : r ≠ 0) {m : WithTop ℕ∞} : ContDiffAt ℝ m (lapseC n k μ c) r := by
  have hi : ContDiffAt ℝ m (fun r : ℝ => r) r := contDiffAt_id
  have h1 : ContDiffAt ℝ m (fun r : ℝ => μ / r ^ n) r := contDiffAt_const.div (hi.pow n) (pow_ne_zero n hr)
  exact (contDiffAt_const.sub h1).sub (contDiffAt_const.mul (hi.pow 2))

/-- The hole. -/
def holeC (n : ℕ) (k μ c : ℝ) : MetricField (n + 3) := stat (-1) k (lapseC n k μ c)

/-- Where it is a metric: `r > 0`, off the horizons, on the chart of the sphere. -/
def domain (n : ℕ) (k μ c : ℝ) : Set (Coord (n + 3)) := {p | 0 < p 1 ∧ lapseC n k μ c (p 1) ≠ 0 ∧ conf k p ≠ 0}

/-- **With `c = −1/L²` it is the tree's anti-de Sitter hole.** -/
theorem ads_is_case (n : ℕ) (k μ L : ℝ) : holeC n k μ (-(1 / L ^ 2)) = hole n k μ L := by
  have e : lapseC n k μ (-(1 / L ^ 2)) = lapse n k μ L := by funext r; unfold lapseC lapse; ring
  rw [holeC, hole, e]

theorem isEinstein_stat {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (n : ℕ) (k μ c : ℝ) : IsEinstein (stat ε k (lapseC n k μ c)) ((n + 2) * c) (domain n k μ c) := by
  rintro p ⟨hr, hF, hc⟩ a b
  have hr' := hr.ne'
  rw [ricci_stat hε (contDiffAt_lapseC k μ c hr') hF hr' hc]
  congr 1
  revert a
  refine forall_index ?_ ?_ fun i => ?_
  · rw [coef_zero, deriv_lapseC k μ c hr', deriv2_lapseC k μ c hr']
    field_simp
    ring
  · rw [coef_one, deriv_lapseC k μ c hr', deriv2_lapseC k μ c hr']
    field_simp
    ring
  · rw [coef_ss, deriv_lapseC k μ c hr', lapseC]
    field_simp
    ring

/-- **The hole solves Einstein's equations in every dimension `d = n + 3`, for either sign of `c`**: `R_ab = (d − 1) c g_ab`. -/
theorem isEinstein_hole (n : ℕ) (k μ c : ℝ) : IsEinstein (holeC n k μ c) ((((n + 3 : ℕ) : ℝ) - 1) * c) (domain n k μ c) := by
  have e : (((n + 3 : ℕ) : ℝ) - 1) * c = (n + 2) * c := by push_cast; ring
  rw [e]; exact isEinstein_stat (Or.inr rfl) n k μ c

/-- **In four dimensions**: `F = 1 − 2M/r − H² r²` has `R_ab = 3H² g_ab`. -/
theorem isEinstein_four (M H : ℝ) : IsEinstein (n := 4) (holeC 1 1 (2 * M) (H ^ 2)) (3 * H ^ 2) (domain 1 1 (2 * M) (H ^ 2)) := by
  have h := isEinstein_hole 1 1 (2 * M) (H ^ 2)
  norm_num at h
  exact h

/-- **Einstein's equations with `Λ = (d − 1)(d − 2) c/2` and no matter.** In four dimensions `Λ = 3c`. -/
theorem einsteinEquation_hole (n : ℕ) (k μ c κ : ℝ) : EinsteinEquation (holeC n k μ c) ((n + 2) * (n + 1) * c / 2) κ (fun _ => 0) (domain n k μ c) := by
  have h := einsteinEquation_of_isEinstein (g := holeC n k μ c) (fun p _ => stat_isSymm _ _ _ p)
    (fun p hp => isUnit_det_stat (by norm_num) hp.2.1 hp.1.ne' hp.2.2) (isEinstein_hole n k μ c) κ
  convert h using 1
  push_cast
  ring

/-- It has one time and the rest space, between the horizons and beyond them. -/
theorem isLorentzianAt_hole {k μ c : ℝ} {p : Coord (n + 3)} (hp : p ∈ domain n k μ c) : IsLorentzianAt (holeC n k μ c) p := by
  obtain ⟨hr, hF, hc⟩ := hp
  rcases lt_or_gt_of_ne hF with h | h
  · have e : holeC n k μ c p = diagExp (sgn (-1) (-1)) (expo k (lapseC n k μ c)) p := stat_eq_diagExp (Or.inr rfl) (by linarith) hr.ne' hc
    have h2 := isLorentzianAt_diagExp (e := sgn (n := n) (-1) (-1)) (f := expo k (lapseC n k μ c)) 1 (forall_index (by simp) (by simp) fun i => by simp) p
    unfold IsLorentzianAt at h2 ⊢
    rwa [e]
  · have e : holeC n k μ c p = diagExp (sgn (-1) 1) (expo k (lapseC n k μ c)) p := stat_eq_diagExp (Or.inl rfl) (by linarith) hr.ne' hc
    have h2 := isLorentzianAt_diagExp (e := sgn (n := n) (-1) 1) (f := expo k (lapseC n k μ c)) 0 (forall_index (by simp) (by simp) fun i => by simp) p
    unfold IsLorentzianAt at h2 ⊢
    rwa [e]

/-- **The function is forced**, up to one number `μ`. -/
theorem lapse_forced {k c a : ℝ} (ha : 0 ≤ a) {F : ℝ → ℝ} (hF : ∀ r > a, ContDiffAt ℝ 2 F r) (hF0 : ∀ r > a, F r ≠ 0)
    (h : IsEinstein (stat (n := n) (-1) k F) ((n + 2) * c) {p | a < p 1 ∧ conf k p ≠ 0}) : ∃ μ : ℝ, ∀ r > a, F r = lapseC n k μ c r := by
  have key : ∀ r > a, n * (k - F r) - r * deriv F r = (n + 2) * c * r ^ 2 := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_le_of_lt ha hr).ne'
    have hc : conf k (pt (n := n) 0 r 0) ≠ 0 := by rw [conf_pt_zero]; exact one_ne_zero
    have h1 := h (pt 0 r 0) ⟨hr, hc⟩ (0 : Fin (n + 1)).succ.succ (0 : Fin (n + 1)).succ.succ
    rw [ricci_stat (Or.inr rfl) (hF r hr) (hF0 r hr) hr0 hc] at h1
    have h2 : stat (-1) k F (pt (n := n) 0 r 0) (0 : Fin (n + 1)).succ.succ (0 : Fin (n + 1)).succ.succ ≠ 0 := by
      rw [stat_apply, if_pos rfl]
      exact statDiag_ne_zero (by norm_num) (hF0 r hr) hr0 hc _
    have h3 := mul_right_cancel₀ h2 h1
    rw [coef_ss] at h3
    simp only [pt_one] at h3
    rwa [div_eq_iff (pow_ne_zero 2 hr0)] at h3
  have hd : ∀ r > a, HasDerivAt (fun r => r ^ n * (F r - k + c * r ^ 2)) 0 r := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_le_of_lt ha hr).ne'
    have h1 := ((hF r hr).differentiableAt (by norm_num)).hasDerivAt
    have h2 := (hasDerivAt_pow n r).fun_mul ((h1.sub_const k).fun_add ((hasDerivAt_pow 2 r).const_mul c))
    refine h2.congr_deriv ?_
    have h3 := key r hr
    have h4 : (n : ℝ) * r ^ (n - 1) * r = n * r ^ n := by
      cases n with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel, pow_succ]; ring
    have h5 : r * (n * r ^ (n - 1) * (F r - k + c * r ^ 2) + r ^ n * (deriv F r + c * (((2 : ℕ) : ℝ) * r ^ (2 - 1)))) = 0 := by
      have : r * (n * r ^ (n - 1) * (F r - k + c * r ^ 2) + r ^ n * (deriv F r + c * (((2 : ℕ) : ℝ) * r ^ (2 - 1)))) =
          (n * r ^ (n - 1) * r) * (F r - k + c * r ^ 2) + r ^ n * (r * deriv F r + 2 * c * r ^ 2) := by norm_num; ring
      rw [this, h4]
      linear_combination (-(r ^ n)) * h3
    exact (mul_eq_zero.mp h5).resolve_left hr0
  obtain ⟨b, hb⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (s := Set.Ioi a) isPreconnected_Ioi
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) fun r hr => (hd r hr).deriv
  refine ⟨-b, fun r hr => ?_⟩
  have hr0 : r ≠ 0 := (lt_of_le_of_lt ha hr).ne'
  have h1 : r ^ n * (F r - k + c * r ^ 2) = b := hb r hr
  unfold lapseC
  rw [← h1]
  field_simp
  ring

/-- There is such a point, for every `k`, `μ` and `c > 0`: far out, beyond the last horizon. -/
theorem domain_nonempty (n : ℕ) (k μ : ℝ) {c : ℝ} (hc : 0 < c) : (domain n k μ c).Nonempty := by
  set R := 1 + (|k| + |μ|) / c with hR
  have h0 : 0 ≤ (|k| + |μ|) / c := by positivity
  have hR1 : 1 ≤ R := by linarith
  have h2 : |μ / R ^ n| ≤ |μ| := by
    rw [abs_div, abs_of_pos (a := R ^ n) (by positivity)]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ hR1)
  have h3 : c + (|k| + |μ|) ≤ c * R ^ 2 := by
    have e : c * R = c + (|k| + |μ|) := by rw [hR]; field_simp
    have f : 0 ≤ c * R * (R - 1) := mul_nonneg (by positivity) (by linarith)
    nlinarith [f]
  refine ⟨pt 0 R 0, by simp only [pt_one]; linarith, ?_, by rw [conf_pt_zero]; exact one_ne_zero⟩
  have h4 : lapseC n k μ c R < 0 := by
    unfold lapseC
    have := le_abs_self k
    have := (abs_le.mp h2).1
    linarith
  simpa using h4.ne

end RH.DeSitterHole
