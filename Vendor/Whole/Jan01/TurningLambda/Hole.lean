import Vendor.Whole.Jan01.TurningLambda.Metric
import Vendor.Whole.Dec24.GravityLaw.KerrVacuum.Vacuum
import Vendor.Whole.Dec24.GravityLaw.AdsHole.Einstein

/-!
# The turning hole with a cosmological constant

**In plain words.** A hole that turns, in a universe with a cosmological constant of either sign, solves Einstein's equations. `Λ` does two things to Kerr's hole: it bends the function of the radius, `(r² + a²)(1 − kr²) − 2Mr` in place of `r² + a² − 2Mr`, and, only because the hole turns, it
also bends the sphere: `(1 − c²)(1 + k a² c²)` in place of `1 − c²`. Here `k = Λ/3`, `c = cos θ`.

* **`isEinstein_turning`**: `R_kj = 3k g_kj`, every mass, every spin, `k` of either sign. **`einstein_equation`**: that is `G + Λ g = 0` with `Λ = 3k`.
* **`turning_kerr`**: with `k = 0` it is the tree's Kerr hole `kerrCos M a`; `turning_still`: with `a = 0` it is the tree's `kerrAnsatz 0 (2Mr + kr⁴)` (`AtRest.lean` carries it on to `RH.DeSitterHole.holeC`, for both signs of `k`).
* `turning_lorentzian`: one time and three directions of space, as long as `1 + k a² > 0`.

**What it teaches.** Without spin `Λ` is a matter of the radius alone. With spin the sphere feels it, and `a² k` is the number that says how much. With `k < 0` and `a² |k| ≥ 1` the sphere no longer closes: in an anti-de Sitter space a hole cannot turn so fast.

**Triviality check.** The metric is Carter's (1968). `isEinstein_turning` is two identities of polynomials once `einstein_at_iff` is there.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TurningLambda

open RH.GravityLaw RH.GravityLaw.KerrVacuum Matrix

/-- The function of the radius; its zeros are the horizons. -/
def QL (M a k r : ℝ) : ℝ := (r ^ 2 + a ^ 2) * (1 - k * r ^ 2) - 2 * M * r
/-- The function of `c = cos θ`. -/
def PL (a k c : ℝ) : ℝ := (1 - c ^ 2) * (1 + k * a ^ 2 * c ^ 2)

/-- **The turning hole with `Λ = 3k`**, mass `M`, spin `a`. -/
def turning (M a k : ℝ) : MetricField 4 := turn a (QL M a k) (PL a k)

theorem hasDerivAt_QL (M a k r : ℝ) : HasDerivAt (QL M a k) (2 * r * (1 - k * r ^ 2) - 2 * k * r * (r ^ 2 + a ^ 2) - 2 * M) r := by
  have h := ((((hasDerivAt_pow 2 r).add_const (a ^ 2)).fun_mul (((hasDerivAt_pow 2 r).const_mul k).const_sub 1))).fun_sub ((hasDerivAt_id' r).const_mul (2 * M))
  exact h.congr_deriv (by norm_num; ring)

theorem deriv_QL (M a k : ℝ) : deriv (QL M a k) = fun r => 2 * r * (1 - k * r ^ 2) - 2 * k * r * (r ^ 2 + a ^ 2) - 2 * M := funext fun r => (hasDerivAt_QL M a k r).deriv

theorem deriv2_QL (M a k r : ℝ) : deriv (deriv (QL M a k)) r = 2 * (1 - k * a ^ 2) - 12 * k * r ^ 2 := by
  rw [deriv_QL]
  have e : (fun r => 2 * r * (1 - k * r ^ 2) - 2 * k * r * (r ^ 2 + a ^ 2) - 2 * M) = fun r => 2 * (1 - k * a ^ 2) * r - 4 * k * r ^ 3 - 2 * M := by funext r; ring
  rw [e, ((((hasDerivAt_id' r).const_mul (2 * (1 - k * a ^ 2))).fun_sub ((hasDerivAt_pow 3 r).const_mul (4 * k))).sub_const (2 * M)).deriv]
  norm_num; ring

theorem hasDerivAt_PL (a k c : ℝ) : HasDerivAt (PL a k) (-(2 * c) * (1 + k * a ^ 2 * c ^ 2) + (1 - c ^ 2) * (2 * k * a ^ 2 * c)) c := by
  have h := ((hasDerivAt_pow 2 c).const_sub 1).fun_mul (((hasDerivAt_pow 2 c).const_mul (k * a ^ 2)).const_add 1)
  exact h.congr_deriv (by push_cast; simp only [pow_one]; ring)

theorem deriv_PL (a k : ℝ) : deriv (PL a k) = fun c => -(2 * c) * (1 + k * a ^ 2 * c ^ 2) + (1 - c ^ 2) * (2 * k * a ^ 2 * c) := funext fun c => (hasDerivAt_PL a k c).deriv

theorem deriv2_PL (a k c : ℝ) : deriv (deriv (PL a k)) c = -(2 * (1 - k * a ^ 2)) - 12 * k * a ^ 2 * c ^ 2 := by
  rw [deriv_PL]
  have e : (fun c => -(2 * c) * (1 + k * a ^ 2 * c ^ 2) + (1 - c ^ 2) * (2 * k * a ^ 2 * c)) = fun c => -(2 * (1 - k * a ^ 2)) * c - 4 * k * a ^ 2 * c ^ 3 := by funext c; ring
  rw [e, (((hasDerivAt_id' c).const_mul (-(2 * (1 - k * a ^ 2)))).fun_sub ((hasDerivAt_pow 3 c).const_mul (4 * k * a ^ 2))).deriv]
  norm_num; ring

theorem smooth_QL (M a k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (QL M a k) := by unfold QL; fun_prop
theorem smooth_PL (a k : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (PL a k) := by unfold PL; fun_prop

/-- Off the ring, the horizons and the axis. -/
abbrev holeDomain (M a k : ℝ) : Set (Coord 4) := turnDomain a (QL M a k) (PL a k)

variable {M a k : ℝ} {q : Coord 4}

theorem alpha_hole (hS : Sg a q ≠ 0) : alpha a (QL M a k) (PL a k) q = 3 * k := by
  rw [alpha, deriv2_QL, deriv_QL, deriv_PL, div_eq_iff (pow_ne_zero 2 hS)]
  simp only [QL, PL, Sg]; ring

theorem beta_hole (hS : Sg a q ≠ 0) : beta a (QL M a k) (PL a k) q = 3 * k := by
  rw [beta, deriv2_PL, deriv_QL, deriv_PL, div_eq_iff (pow_ne_zero 2 hS)]
  simp only [QL, PL, Sg]; ring

/-- **The turning hole with a cosmological constant solves Einstein's equations**: `R_kj = Λ g_kj`, `Λ = 3k` of either sign. -/
theorem isEinstein_turning (M a k : ℝ) : IsEinstein (turning M a k) (3 * k) (holeDomain M a k) := fun _ hq =>
  (einstein_at_iff hq (smooth_QL M a k).contDiffAt (smooth_PL a k).contDiffAt _).2 ⟨alpha_hole hq.1, beta_hole hq.1⟩

/-- **Einstein's equation with `Λ = 3k` and no matter.** -/
theorem einstein_equation (M a k κ : ℝ) : EinsteinEquation (turning M a k) (3 * k) κ (fun _ => 0) (holeDomain M a k) := by
  have h := AdsHole.einsteinEquation_of_isEinstein (g := turning M a k) (fun p _ => turn_symm _ _ _ p)
    (fun p hp => by rw [turning, det_turn hp]; exact isUnit_iff_ne_zero.2 (neg_ne_zero.2 (pow_ne_zero 2 hp.1))) (isEinstein_turning M a k) κ
  convert h using 1
  push_cast; ring

/-- There is such a point, whatever `M`, `a` and `k` are. -/
theorem holeDomain_nonempty (M a k : ℝ) : (holeDomain M a k).Nonempty := by
  have hp : PL a k 0 = 1 := by simp [PL]
  have key : ∀ s : ℝ, 0 < s → 1 - k * s ^ 2 ≠ 0 → (holeDomain M a k).Nonempty := fun s hs h => by
    by_cases h1 : QL M a k s = 0
    · refine ⟨![0, -s, 0, 0], ?_, ?_, ?_⟩
      · show (-s) ^ 2 + a ^ 2 * (0 : ℝ) ^ 2 ≠ 0; rw [show (-s) ^ 2 + a ^ 2 * (0 : ℝ) ^ 2 = s ^ 2 by ring]; positivity
      · show QL M a k (-s) ≠ 0
        intro h2
        have h3 : (s ^ 2 + a ^ 2) * (1 - k * s ^ 2) = 0 := by unfold QL at h1 h2; linear_combination (h1 + h2) / 2
        exact (mul_ne_zero (by positivity) h) h3
      · show PL a k 0 ≠ 0; rw [hp]; exact one_ne_zero
    · refine ⟨![0, s, 0, 0], ?_, h1, ?_⟩
      · show s ^ 2 + a ^ 2 * (0 : ℝ) ^ 2 ≠ 0; positivity
      · show PL a k 0 ≠ 0; rw [hp]; exact one_ne_zero
  by_cases h : 1 - k * 1 ^ 2 = 0
  · exact key 2 two_pos fun h2 => by linarith
  · exact key 1 one_pos h

theorem PL_pos (hk : 0 < 1 + k * a ^ 2) {c : ℝ} (h1 : -1 < c) (h2 : c < 1) : 0 < PL a k c := by
  have hc : 0 < 1 - c ^ 2 := by nlinarith
  refine mul_pos hc ?_
  nlinarith [mul_nonneg (sq_nonneg c) hk.le]

/-- One time and three directions of space. -/
theorem turning_lorentzian (hk : 0 < 1 + k * a ^ 2) (hq : q ∈ holeDomain M a k) (h1 : -1 < q 2) (h2 : q 2 < 1) : IsLorentzianAt (turning M a k) q := isLorentzianAt_turn hq (PL_pos hk h1 h2)

/-! ## Without `Λ`, and without spin -/

/-- **Without `Λ` it is the tree's Kerr hole.** -/
theorem turning_kerr (M a : ℝ) (hS : Sg a q ≠ 0) : turning M a 0 q = kerrCos M a q := by
  rw [kerrCos, ← turn_kerrAnsatz a _ hS, turning]
  congr 1 <;> funext x <;> simp only [QL, PL, kerrH] <;> ring

/-- **Without spin it is the hole at rest with `Λ`**, in the tree's form with one function of the radius. -/
theorem turning_still (M k : ℝ) (hS : Sg 0 q ≠ 0) : turning M 0 k q = kerrAnsatz 0 (fun s => 2 * M * s + k * s ^ 4) q := by
  rw [← turn_kerrAnsatz 0 _ hS, turning]
  congr 1 <;> funext x <;> simp only [QL, PL] <;> ring

end RH.TurningLambda
