import Vendor.Whole.Dec24.GravityLaw.AdsHole.Metric
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Sqrt

/-!
# The anti-de Sitter black hole solves Einstein's equations, in every dimension

`hole n k μ L` is the metric `−f dt² + dr²/f + r² dΣ²` on `ℝ^{n+3}`, `f = k − μ/rⁿ + r²/L²`, with `dΣ²` the
`(n + 1)`-dimensional metric of constant curvature `k`: spherical, planar and hyperbolic horizons at `k = 1, 0, −1`. The
spacetime dimension is `d = n + 3`.

* `isEinstein_stat_lapse`, `isEinstein_hole`: `R_{ab} = −(d − 1)/L² g_{ab}` where `r > 0`, `f ≠ 0`; `isEinstein_hole_four`,
  `isEinstein_hole_five` are `d = 4, 5`.
* `einsteinEquation_hole`: `G_{ab} + Λ g_{ab} = 0` with `Λ = −(d − 1)(d − 2)/(2L²)`.
* `lapse_of_isEinstein`: the function `f` is forced: a metric of the form `stat` with this Einstein constant has
  `F = k − μ/rⁿ + r²/L²` for some number `μ`.

On the proof path: the horizon radius, the temperature and the free energy of the record's anti-de Sitter hole are taken from
this metric.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.AdsHole

open scoped BigOperators Topology Matrix
open Filter Matrix
open RH.GravityLaw.Calculus

variable {n : ℕ}

/-! ## Einstein metrics and Einstein's equations -/

/-- The scalar curvature of an Einstein metric is its constant times the dimension. -/
theorem scalarCurvature_of_einstein {m : ℕ} {g : MetricField m} {c : ℝ} {p : Coord m} (hs : (g p).IsSymm)
    (hd : IsUnit (g p).det) (h : ∀ a b, ricci g a b p = c * g p a b) : scalarCurvature g p = c * m := by
  have e : ∀ a, ∑ b, inverseMetric g p a b * ricci g a b p = c * (inverseMetric g p * g p) a a := by
    intro a
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [h, hs.apply a b]
    ring
  rw [scalarCurvature, Finset.sum_congr rfl fun a _ => e a, inverseMetric, Matrix.nonsing_inv_mul _ hd]
  simp [mul_comm]

/-- An Einstein metric with constant `c` in dimension `m` satisfies `G + Λ g = 0` with `Λ = (m − 2)c/2`. -/
theorem einsteinEquation_of_isEinstein {m : ℕ} {g : MetricField m} {c : ℝ} {U : Set (Coord m)}
    (hs : ∀ p ∈ U, (g p).IsSymm) (hd : ∀ p ∈ U, IsUnit (g p).det) (h : IsEinstein g c U) (κ : ℝ) :
    EinsteinEquation g ((m - 2) * c / 2) κ (fun _ => 0) U := by
  intro p hp a b
  rw [einsteinTensor, h p hp, scalarCurvature_of_einstein (hs p hp) (hd p hp) (h p hp)]
  show _ = κ * (0 : ℝ)
  ring

/-! ## The lapse -/

/-- `f(r) = k − μ/rⁿ + r²/L²`. -/
def lapse (n : ℕ) (k μ L r : ℝ) : ℝ := k - μ / r ^ n + r ^ 2 / L ^ 2

theorem hasDerivAt_inv_pow (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun r : ℝ => 1 / r ^ n) (-(n / r ^ (n + 1))) r := by
  have h := (hasDerivAt_pow n r).fun_inv (pow_ne_zero n hr)
  simp only [one_div]
  refine h.congr_deriv ?_
  cases n with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel]; field_simp; ring

theorem hasDerivAt_lapse (k μ L : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (lapse n k μ L) (n * μ / r ^ (n + 1) + 2 * r / L ^ 2) r := by
  have h1 := ((hasDerivAt_inv_pow n hr).const_mul μ).const_sub k
  have h2 := (hasDerivAt_pow 2 r).div_const (L ^ 2)
  have h3 := h1.fun_add h2
  have e : lapse n k μ L = fun r => k - μ * (1 / r ^ n) + r ^ 2 / L ^ 2 := by
    funext r; unfold lapse; ring
  rw [e]
  refine h3.congr_deriv ?_
  norm_num
  ring

theorem deriv_lapse (k μ L : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (lapse n k μ L) r = n * μ / r ^ (n + 1) + 2 * r / L ^ 2 := (hasDerivAt_lapse k μ L hr).deriv

theorem deriv2_lapse (k μ L : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (lapse n k μ L)) r = -(n * (n + 1) * μ / r ^ (n + 2)) + 2 / L ^ 2 := by
  have hev : deriv (lapse n k μ L) =ᶠ[𝓝 r] fun r => n * μ * (1 / r ^ (n + 1)) + 2 / L ^ 2 * r := by
    filter_upwards [isOpen_ne.mem_nhds hr] with x hx
    rw [deriv_lapse k μ L hx]; ring
  rw [hev.deriv_eq]
  have h := ((hasDerivAt_inv_pow (n + 1) hr).const_mul (n * μ)).fun_add ((hasDerivAt_id' r).const_mul (2 / L ^ 2))
  rw [h.deriv]
  push_cast
  ring

theorem contDiffAt_lapse (k μ L : ℝ) {r : ℝ} (hr : r ≠ 0) {m : WithTop ℕ∞} : ContDiffAt ℝ m (lapse n k μ L) r := by
  have hi : ContDiffAt ℝ m (fun r : ℝ => r) r := contDiffAt_id
  have h1 : ContDiffAt ℝ m (fun r : ℝ => μ / r ^ n) r := contDiffAt_const.div (hi.pow n) (pow_ne_zero n hr)
  exact (contDiffAt_const.sub h1).add ((hi.pow 2).div_const _)

/-! ## The hole -/

/-- The static black hole of anti-de Sitter space of radius `L` in spacetime dimension `n + 3`:
`−f dt² + dr²/f + r² dΣ²`, `f = k − μ/rⁿ + r²/L²`. -/
def hole (n : ℕ) (k μ L : ℝ) : MetricField (n + 3) := stat (-1) k (lapse n k μ L)

/-- Its Euclidean section `f dτ² + dr²/f + r² dΣ²`. -/
def euclid (n : ℕ) (k μ L : ℝ) : MetricField (n + 3) := stat 1 k (lapse n k μ L)

/-- The domain of the chart: `r > 0`, `f ≠ 0`, and `1 + k|x|²/4 ≠ 0`. -/
def holeDomain (n : ℕ) (k μ L : ℝ) : Set (Coord (n + 3)) := {p | 0 < p 1 ∧ lapse n k μ L (p 1) ≠ 0 ∧ conf k p ≠ 0}

/-- The point `(t, r, x)`. -/
def pt (t r : ℝ) (x : Fin (n + 1) → ℝ) : Coord (n + 3) := vecCons t (vecCons r x)

@[simp] theorem pt_zero (t r : ℝ) (x : Fin (n + 1) → ℝ) : pt t r x 0 = t := rfl
@[simp] theorem pt_one (t r : ℝ) (x : Fin (n + 1) → ℝ) : pt t r x 1 = r := rfl
@[simp] theorem pt_ss (t r : ℝ) (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : pt t r x i.succ.succ = x i := rfl

theorem conf_pt (k t r : ℝ) (x : Fin (n + 1) → ℝ) : conf k (pt t r x) = 1 + k / 4 * ∑ i, x i ^ 2 := by simp [conf]

theorem conf_pt_zero (k t r : ℝ) : conf k (pt (n := n) t r 0) = 1 := by simp [conf_pt]

theorem conf_pos {k : ℝ} (hk : 0 ≤ k) (p : Coord (n + 3)) : 0 < conf k p := by
  unfold conf; positivity

/-- **The domain is nonempty**, for every `k`, `μ` and `L ≠ 0`. -/
theorem holeDomain_nonempty (n : ℕ) (k μ : ℝ) {L : ℝ} (hL : L ≠ 0) : (holeDomain n k μ L).Nonempty := by
  have hL2 : 0 < L ^ 2 := by positivity
  set R := √(1 + L ^ 2 * (|k| + |μ| + 1)) with hR
  have h1 : R ^ 2 = 1 + L ^ 2 * (|k| + |μ| + 1) := Real.sq_sqrt (by positivity)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR1 : 1 ≤ R := by
    have : 0 ≤ L ^ 2 * (|k| + |μ| + 1) := by positivity
    nlinarith
  have h2 : |μ / R ^ n| ≤ |μ| := by
    rw [abs_div, abs_of_pos (a := R ^ n) (by positivity)]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ hR1)
  have h3 : R ^ 2 / L ^ 2 = 1 / L ^ 2 + (|k| + |μ| + 1) := by rw [h1]; field_simp
  refine ⟨pt 0 R 0, by simp only [pt_one]; linarith, ?_, by rw [conf_pt_zero]; exact one_ne_zero⟩
  have h4 : 0 < lapse n k μ L R := by
    unfold lapse
    rw [h3]
    have := neg_abs_le k
    have := (abs_le.mp h2).2
    have : 0 < 1 / L ^ 2 := by positivity
    linarith
  simpa using h4.ne'

/-! ## Einstein's equations -/

/-- **`stat ε k f` with `f = k − μ/rⁿ + r²/L²` is an Einstein metric with constant `−(n + 2)/L²`**, Lorentzian (`ε = −1`) and
Euclidean (`ε = 1`), for every curvature `k` of the horizon. -/
theorem isEinstein_stat_lapse {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (n : ℕ) (k μ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    IsEinstein (stat ε k (lapse n k μ L)) (-(n + 2) / L ^ 2) (holeDomain n k μ L) := by
  rintro p ⟨hr, hF, hc⟩ a b
  have hr' := hr.ne'
  rw [ricci_stat hε (contDiffAt_lapse k μ L hr') hF hr' hc]
  congr 1
  revert a
  refine forall_index ?_ ?_ fun i => ?_
  · rw [coef_zero, deriv_lapse k μ L hr', deriv2_lapse k μ L hr']
    field_simp
    ring
  · rw [coef_one, deriv_lapse k μ L hr', deriv2_lapse k μ L hr']
    field_simp
    ring
  · rw [coef_ss, deriv_lapse k μ L hr', lapse]
    field_simp
    ring

/-- **The anti-de Sitter hole solves Einstein's equations in every spacetime dimension `d = n + 3`**:
`R_{ab} = −(d − 1)/L² g_{ab}`. -/
theorem isEinstein_hole (n : ℕ) (k μ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    IsEinstein (hole n k μ L) (-(((n + 3 : ℕ) : ℝ) - 1) / L ^ 2) (holeDomain n k μ L) := by
  have h := isEinstein_stat_lapse (ε := -1) (Or.inr rfl) n k μ hL
  have e : -(((n + 3 : ℕ) : ℝ) - 1) / L ^ 2 = -(n + 2) / L ^ 2 := by push_cast; ring
  rw [e]; exact h

theorem hole_four_eq (k μ L : ℝ) : hole 1 k μ L = fun q : Coord 4 => Matrix.diagonal
    ![-(k - μ / q 1 + q 1 ^ 2 / L ^ 2), (k - μ / q 1 + q 1 ^ 2 / L ^ 2)⁻¹,
      (q 1 / (1 + k / 4 * (q 2 ^ 2 + q 3 ^ 2))) ^ 2, (q 1 / (1 + k / 4 * (q 2 ^ 2 + q 3 ^ 2))) ^ 2] := by
  funext q
  unfold hole stat
  congr 1
  funext i
  have hc : conf (n := 1) k q = 1 + k / 4 * (q 2 ^ 2 + q 3 ^ 2) := by
    unfold conf; rw [Fin.sum_univ_two]; rfl
  fin_cases i
  · show -1 * lapse 1 k μ L (q 1) = _
    simp [lapse]
  · show (lapse 1 k μ L (q 1))⁻¹ = _
    simp [lapse]
  · show (q 1 / conf (n := 1) k q) ^ 2 = _
    rw [hc]; rfl
  · show (q 1 / conf (n := 1) k q) ^ 2 = _
    rw [hc]; rfl

/-- **Dimension 4**: `−f dt² + dr²/f + r² dΣ₂²`, `f = k − μ/r + r²/L²`, has `R_{ab} = −(3/L²) g_{ab}`. -/
theorem isEinstein_hole_four (k μ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    IsEinstein (n := 4) (hole 1 k μ L) (-3 / L ^ 2) (holeDomain 1 k μ L) := by
  have h := isEinstein_hole 1 k μ hL
  norm_num at h
  exact h

theorem hole_five_eq (k μ L : ℝ) : hole 2 k μ L = fun q : Coord 5 => Matrix.diagonal
    ![-(k - μ / q 1 ^ 2 + q 1 ^ 2 / L ^ 2), (k - μ / q 1 ^ 2 + q 1 ^ 2 / L ^ 2)⁻¹,
      (q 1 / (1 + k / 4 * (q 2 ^ 2 + q 3 ^ 2 + q 4 ^ 2))) ^ 2, (q 1 / (1 + k / 4 * (q 2 ^ 2 + q 3 ^ 2 + q 4 ^ 2))) ^ 2,
      (q 1 / (1 + k / 4 * (q 2 ^ 2 + q 3 ^ 2 + q 4 ^ 2))) ^ 2] := by
  funext q
  unfold hole stat
  congr 1
  funext i
  have hc : conf (n := 2) k q = 1 + k / 4 * (q 2 ^ 2 + q 3 ^ 2 + q 4 ^ 2) := by
    unfold conf; rw [Fin.sum_univ_three]; rfl
  fin_cases i
  · show -1 * lapse 2 k μ L (q 1) = _
    simp [lapse]
  · show (lapse 2 k μ L (q 1))⁻¹ = _
    simp [lapse]
  · show (q 1 / conf (n := 2) k q) ^ 2 = _
    rw [hc]; rfl
  · show (q 1 / conf (n := 2) k q) ^ 2 = _
    rw [hc]; rfl
  · show (q 1 / conf (n := 2) k q) ^ 2 = _
    rw [hc]; rfl

/-- **Dimension 5**: `−f dt² + dr²/f + r² dΣ₃²`, `f = k − μ/r² + r²/L²`, has `R_{ab} = −(4/L²) g_{ab}`. -/
theorem isEinstein_hole_five (k μ : ℝ) {L : ℝ} (hL : L ≠ 0) :
    IsEinstein (n := 5) (hole 2 k μ L) (-4 / L ^ 2) (holeDomain 2 k μ L) := by
  have h := isEinstein_hole 2 k μ hL
  norm_num at h
  exact h

/-! ## Signature, determinant, and the equation with a cosmological constant -/

theorem stat_isSymm (ε k : ℝ) (F : ℝ → ℝ) (p : Coord (n + 3)) : (stat ε k F p).IsSymm := Matrix.isSymm_diagonal _

theorem statDiag_ne_zero {ε k : ℝ} {F : ℝ → ℝ} {p : Coord (n + 3)} (hε : ε ≠ 0) (hF : F (p 1) ≠ 0) (hr : p 1 ≠ 0)
    (hc : conf k p ≠ 0) : ∀ i, statDiag ε k F p i ≠ 0 :=
  forall_index (mul_ne_zero hε hF) (inv_ne_zero hF) fun _ => pow_ne_zero 2 (div_ne_zero hr hc)

/-- The determinant of `stat ε k F` is `ε (r/(1 + k|x|²/4))^{2(n+1)}`. -/
theorem det_stat {ε k : ℝ} {F : ℝ → ℝ} {p : Coord (n + 3)} (hF : F (p 1) ≠ 0) :
    (stat ε k F p).det = ε * ((p 1 / conf k p) ^ 2) ^ (n + 1) := by
  rw [stat, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have h : ∀ i : Fin (n + 1), statDiag ε k F p i.succ.succ = (p 1 / conf k p) ^ 2 := fun i => rfl
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  show ε * F (p 1) * ((F (p 1))⁻¹ * _) = _
  field_simp

theorem isUnit_det_stat {ε k : ℝ} {F : ℝ → ℝ} {p : Coord (n + 3)} (hε : ε ≠ 0) (hF : F (p 1) ≠ 0) (hr : p 1 ≠ 0)
    (hc : conf k p ≠ 0) : IsUnit (stat ε k F p).det := by
  rw [det_stat hF]
  exact (mul_ne_zero hε (pow_ne_zero _ (pow_ne_zero 2 (div_ne_zero hr hc)))).isUnit

/-- **The hole is Lorentzian on its whole domain**, outside the horizon and inside it. -/
theorem isLorentzianAt_hole {k μ L : ℝ} {p : Coord (n + 3)} (hp : p ∈ holeDomain n k μ L) :
    IsLorentzianAt (hole n k μ L) p := by
  obtain ⟨hr, hF, hc⟩ := hp
  rcases lt_or_gt_of_ne hF with h | h
  · have e : hole n k μ L p = diagExp (sgn (-1) (-1)) (expo k (lapse n k μ L)) p :=
      stat_eq_diagExp (Or.inr rfl) (by linarith) hr.ne' hc
    have h2 := isLorentzianAt_diagExp (e := sgn (n := n) (-1) (-1)) (f := expo k (lapse n k μ L)) 1
      (forall_index (by simp [zero_ne_one']) (by simp) fun i => by simp) p
    unfold IsLorentzianAt at h2 ⊢
    rwa [e]
  · have e : hole n k μ L p = diagExp (sgn (-1) 1) (expo k (lapse n k μ L)) p :=
      stat_eq_diagExp (Or.inl rfl) (by linarith) hr.ne' hc
    have h2 := isLorentzianAt_diagExp (e := sgn (n := n) (-1) 1) (f := expo k (lapse n k μ L)) 0
      (forall_index (by simp) (by simp) fun i => by simp) p
    unfold IsLorentzianAt at h2 ⊢
    rwa [e]

/-- **Einstein's equations with cosmological constant `Λ = −(d − 1)(d − 2)/(2L²)` and no matter**, `d = n + 3`. -/
theorem einsteinEquation_hole (n : ℕ) (k μ : ℝ) {L : ℝ} (hL : L ≠ 0) (κ : ℝ) :
    EinsteinEquation (hole n k μ L) (-((n + 2) * (n + 1)) / (2 * L ^ 2)) κ (fun _ => 0) (holeDomain n k μ L) := by
  have h := einsteinEquation_of_isEinstein (g := hole n k μ L) (fun p _ => stat_isSymm _ _ _ p)
    (fun p hp => isUnit_det_stat (by norm_num) hp.2.1 hp.1.ne' hp.2.2) (isEinstein_hole n k μ hL) κ
  convert h using 1
  push_cast
  field_simp
  ring

/-! ## The lapse is forced by the equations -/

/-- **The law fixes the lapse**: if `F` is `C²` and nonzero on `r > a ≥ 0` and the static metric with a horizon of curvature `k`
is Einstein there with constant `−(n + 2)/L²`, then `F = k − μ/rⁿ + r²/L²` on `r > a` for one number `μ`. -/
theorem lapse_of_isEinstein {k L a : ℝ} (hL : L ≠ 0) (ha : 0 ≤ a) {F : ℝ → ℝ} (hF : ∀ r > a, ContDiffAt ℝ 2 F r)
    (hF0 : ∀ r > a, F r ≠ 0)
    (h : IsEinstein (stat (n := n) (-1) k F) (-(n + 2) / L ^ 2) {p | a < p 1 ∧ conf k p ≠ 0}) :
    ∃ μ : ℝ, ∀ r > a, F r = lapse n k μ L r := by
  have key : ∀ r > a, n * (k - F r) - r * deriv F r = -(n + 2) / L ^ 2 * r ^ 2 := by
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
    rw [div_eq_iff (pow_ne_zero 2 hr0)] at h3
    exact h3
  have hd : ∀ r > a, HasDerivAt (fun r => r ^ n * (F r - k - r ^ 2 / L ^ 2)) 0 r := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_le_of_lt ha hr).ne'
    have h1 := ((hF r hr).differentiableAt (by norm_num)).hasDerivAt
    have h2 := (hasDerivAt_pow n r).fun_mul ((h1.sub_const k).fun_sub ((hasDerivAt_pow 2 r).div_const (L ^ 2)))
    refine h2.congr_deriv ?_
    have h3 := key r hr
    have h4 : (n : ℝ) * r ^ (n - 1) * r = n * r ^ n := by
      cases n with
      | zero => simp
      | succ m => rw [Nat.add_sub_cancel, pow_succ]; ring
    have h5 : r * (n * r ^ (n - 1) * (F r - k - r ^ 2 / L ^ 2) +
        r ^ n * (deriv F r - ((2 : ℕ) : ℝ) * r ^ (2 - 1) / L ^ 2)) = 0 := by
      have : r * (n * r ^ (n - 1) * (F r - k - r ^ 2 / L ^ 2) +
          r ^ n * (deriv F r - ((2 : ℕ) : ℝ) * r ^ (2 - 1) / L ^ 2)) =
          (n * r ^ (n - 1) * r) * (F r - k - r ^ 2 / L ^ 2) + r ^ n * (r * deriv F r - 2 * r ^ 2 / L ^ 2) := by
        norm_num; ring
      rw [this, h4]
      linear_combination (-(r ^ n)) * h3
    exact (mul_eq_zero.mp h5).resolve_left hr0
  obtain ⟨c, hc⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero (s := Set.Ioi a) isPreconnected_Ioi
    (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt) fun r hr => (hd r hr).deriv
  refine ⟨-c, fun r hr => ?_⟩
  have hr0 : r ≠ 0 := (lt_of_le_of_lt ha hr).ne'
  have h1 : r ^ n * (F r - k - r ^ 2 / L ^ 2) = c := hc r hr
  unfold lapse
  rw [← h1]
  field_simp
  ring

/-! ## The horizon -/

/-- The parameter `μ` of the hole whose horizon is at `r₊`: `μ = r₊ⁿ (k + r₊²/L²)`. -/
def massOf (n : ℕ) (k L rp : ℝ) : ℝ := rp ^ n * (k + rp ^ 2 / L ^ 2)

/-- `r₊` is a zero of `f` exactly when `μ = r₊ⁿ (k + r₊²/L²)`. -/
theorem lapse_eq_zero_iff {k μ L rp : ℝ} (h : rp ≠ 0) : lapse n k μ L rp = 0 ↔ μ = massOf n k L rp := by
  have h1 : rp ^ n ≠ 0 := pow_ne_zero n h
  unfold lapse massOf
  constructor
  · intro e
    have : μ / rp ^ n = k + rp ^ 2 / L ^ 2 := by linarith
    rw [div_eq_iff h1] at this
    rw [this]; ring
  · rintro rfl
    rw [mul_div_cancel_left₀ _ h1]; ring

/-- The slope of `f` at the horizon: `f'(r₊) = nk/r₊ + (n + 2)r₊/L²`. -/
theorem deriv_lapse_horizon {k μ L rp : ℝ} (h : rp ≠ 0) (h0 : lapse n k μ L rp = 0) :
    deriv (lapse n k μ L) rp = n * k / rp + (n + 2) * rp / L ^ 2 := by
  rw [deriv_lapse k μ L h, (lapse_eq_zero_iff h).1 h0, massOf]
  field_simp
  ring

/-- For `k ≥ 0` the function `f` is positive outside its zero `r₊`: `r₊` is the outermost horizon. -/
theorem lapse_pos {k μ L rp r : ℝ} (hk : 0 ≤ k) (hL : L ≠ 0) (h : 0 < rp) (h0 : lapse n k μ L rp = 0) (hr : rp < r) :
    0 < lapse n k μ L r := by
  have hr0 : 0 < r := h.trans hr
  have hL2 : 0 < L ^ 2 := by positivity
  have h1 : 0 < rp ^ n := pow_pos h n
  have h2 : 0 < r ^ n := pow_pos hr0 n
  have h3 : rp ^ n ≤ r ^ n := pow_le_pow_left₀ h.le hr.le n
  have h4 : rp ^ 2 < r ^ 2 := by nlinarith
  have h5 : massOf n k L rp < r ^ n * (k + r ^ 2 / L ^ 2) := by
    unfold massOf
    have h6 : k + rp ^ 2 / L ^ 2 < k + r ^ 2 / L ^ 2 := by gcongr
    have h7 : 0 ≤ k + rp ^ 2 / L ^ 2 := by positivity
    calc rp ^ n * (k + rp ^ 2 / L ^ 2) ≤ r ^ n * (k + rp ^ 2 / L ^ 2) := by gcongr
      _ < _ := by gcongr
  rw [← (lapse_eq_zero_iff h.ne').1 h0] at h5
  unfold lapse
  have : μ / r ^ n < k + r ^ 2 / L ^ 2 := by rw [div_lt_iff₀ h2]; linarith
  linarith

end RH.GravityLaw.AdsHole
