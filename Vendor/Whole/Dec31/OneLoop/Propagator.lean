import Vendor.Whole.Dec31.OneLoop.Transfer
import Vendor.Whole.Nov17.YmGapNewer.GoldenTree
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# The propagator: the trees' Green's function, the transfer matrix and the one-loop determinant are one resolvent

Tom, 2026-12-31: "feynman and propigator quantum mechnanics", "qed qft stuff", "Prove it".

The tree had the lattice propagator three times under other names: the Green's function `C u^{d(x,y)}` of `(u⁻¹ + q u) − A` on the
`(q+1)`-regular tree (`YangMills.GoldenTree.greens_function`, `PrimeTrees.photon_greens_function`), the transfer matrix `T_a = [[a, −1], [1, 0]]`
of the twisted box's modes (`RH.OneLoop.Tm`, `trace_boost`, `trace_rotation`, `circ_det_trace`), and the one-loop determinant. Here they are
one object, with `a = u + u⁻¹` (`u = e^{−θ}`: a mass `θ` per step).

* **`line_green`**: on `ℤ`, `G(n) = u^{|n|}/(u⁻¹ − u)` inverts `a − S − S⁻¹`, over any field: Feynman's propagator of a particle hopping on a line.
* **`tree_one_kernel`**: the tree of degree `2` is the line (`lineCoord`, a bijection, `tree_one_dist`), and the tree's Green's function at
  `q = 1` is `G`, amplitude and all.
* **`circ_green`**: on the circle of `t` sites, `G_t(n) = (uⁿ + u^{t−n}) / ((u⁻¹ − u)(1 − uᵗ))`, the sum of `G` over the images, inverts the
  same operator.
* **`jacobi`**: `d/du log(tr T_aᵗ − 2) = t · G_t(0) · da/du`: the propagator at coincident points, summed over the sites, is the derivative of
  the one-loop log-determinant in the mass (the tadpole is the mass derivative of the free energy).
* **`feynman_real_time`**: at `a = 2 cos θ`, `u = e^{iθ}`, `G(n) = e^{i|n|θ}/(−2i sin θ)` inverts `2 cos θ − S − S⁻¹`: the real-time propagator,
  the same formula rotated, `θ ↦ iθ`. **`massless_edge`**: at `a = 2`, the trees' photon point `q + 1` at `q = 1`, `tr T₂ᵗ − 2 = 0`:
  the determinant vanishes, the constant is a zero mode and there is no propagator on the circle.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Propagator

open Real

/-! ## The line -/

section line

variable {K : Type*} [Field K]

/-- The propagator on the line. -/
def lineG (u : K) (n : ℤ) : K := u ^ n.natAbs / (u⁻¹ - u)

/-- **Feynman's propagator on the line**: `(u + u⁻¹) G(n) − G(n + 1) − G(n − 1) = δ_{n0}`. -/
theorem line_green {u : K} (hu : u ≠ 0) (h1 : u⁻¹ - u ≠ 0) (n : ℤ) :
    (u + u⁻¹) * lineG u n - lineG u (n + 1) - lineG u (n - 1) = if n = 0 then 1 else 0 := by
  unfold lineG
  rcases lt_trichotomy n 0 with h | rfl | h
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -((k + 1 : ℕ) : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    have e1 : (-((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
    have e2 : (-((k + 1 : ℕ) : ℤ) + 1).natAbs = k := by omega
    have e3 : (-((k + 1 : ℕ) : ℤ) - 1).natAbs = k + 2 := by omega
    rw [e1, e2, e3, if_neg (by omega), mul_div_assoc', ← sub_div, ← sub_div, div_eq_zero_iff]
    left
    field_simp
    ring
  · rw [if_pos rfl, mul_div_assoc', ← sub_div, ← sub_div, div_eq_one_iff_eq h1]
    simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 1 : ℕ) : ℤ) := ⟨(n - 1).toNat, by omega⟩
    have e1 : (((k + 1 : ℕ) : ℤ)).natAbs = k + 1 := by omega
    have e2 : (((k + 1 : ℕ) : ℤ) + 1).natAbs = k + 2 := by omega
    have e3 : (((k + 1 : ℕ) : ℤ) - 1).natAbs = k := by omega
    rw [e1, e2, e3, if_neg (by omega), mul_div_assoc', ← sub_div, ← sub_div, div_eq_zero_iff]
    left
    field_simp
    ring

end line

/-! ## The tree of degree two is the line -/

open YangMills.GoldenTree in
/-- The sites of the tree of degree two, numbered along the line. -/
def lineCoord : Vertex 1 → ℤ
  | (true, v) => v.length
  | (false, v) => -(v.length : ℤ) - 1

open YangMills.GoldenTree in
theorem wdist_one (v w : List (Fin 1)) : wdist v w = ((v.length : ℤ) - w.length).natAbs := by
  induction v generalizing w with
  | nil => cases w <;> simp <;> omega
  | cons a v ih =>
    cases w with
    | nil => simp; omega
    | cons b w =>
      rw [wdist_cons_cons, if_pos (Subsingleton.elim a b), ih]
      simp

open YangMills.GoldenTree in
theorem tree_one_dist (x y : Vertex 1) : dist x y = (lineCoord x - lineCoord y).natAbs := by
  obtain ⟨bx, v⟩ := x
  obtain ⟨b, w⟩ := y
  cases bx <;> cases b <;> simp [YangMills.GoldenTree.dist, lineCoord, wdist_one] <;> omega

theorem list_one_ext {v w : List (Fin 1)} (h : v.length = w.length) : v = w :=
  List.ext_get h fun _ _ _ => Subsingleton.elim _ _

theorem lineCoord_bijective : Function.Bijective lineCoord := by
  constructor
  · rintro ⟨bx, v⟩ ⟨b, w⟩ h
    cases bx <;> cases b <;> simp [lineCoord] at h <;> first
      | omega
      | exact Prod.ext rfl (list_one_ext (by omega))
  · intro n
    rcases le_or_gt 0 n with h | h
    · exact ⟨(true, List.replicate n.toNat 0), by simp [lineCoord]; omega⟩
    · exact ⟨(false, List.replicate (-n - 1).toNat 0), by simp [lineCoord]; omega⟩

open YangMills.GoldenTree in
/-- **The tree's Green's function at `q = 1` is the line's propagator**, amplitude and all. -/
theorem tree_one_kernel {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (x y : Vertex 1) :
    kernel (u / (1 - u ^ 2)) u x y = lineG u (lineCoord x - lineCoord y) := by
  unfold kernel lineG
  rw [tree_one_dist]
  have h2 : 1 - u ^ 2 ≠ 0 := by nlinarith
  field_simp

open YangMills.GoldenTree in
/-- So the tree's equation at `q = 1` is the line's: `(u⁻¹ + u) K − A K = δ`. -/
theorem tree_one_green {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (x y : Vertex 1) :
    (u⁻¹ + u) * lineG u (lineCoord x - lineCoord y) - adj (fun z => lineG u (lineCoord z - lineCoord y)) x = if x = y then 1 else 0 := by
  have h := greens_function (q := 1) hu0 hu1 x y
  simp only [Nat.cast_one, one_mul] at h
  simp only [tree_one_kernel hu0 hu1] at h
  exact h

/-! ## The circle -/

section circle

variable {K : Type*} [Field K]

/-- The propagator on the circle of `t` sites: the line's, summed over the images. -/
def circG (u : K) (t n : ℕ) : K := (u ^ n + u ^ (t - n)) / ((u⁻¹ - u) * (1 - u ^ t))

/-- **The propagator on the circle.** -/
theorem circ_green {u : K} (hu : u ≠ 0) (h1 : u⁻¹ - u ≠ 0) {t : ℕ} (ht1 : 1 - u ^ t ≠ 0) (ht : 2 ≤ t) {n : ℕ} (hn : n < t) :
    (u + u⁻¹) * circG u t n - circG u t ((n + 1) % t) - circG u t ((n + t - 1) % t) = if n = 0 then 1 else 0 := by
  unfold circG
  have hD : (u⁻¹ - u) * (1 - u ^ t) ≠ 0 := mul_ne_zero h1 ht1
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · obtain ⟨m, rfl⟩ : ∃ m, t = m + 2 := ⟨t - 2, by omega⟩
    rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < m + 2), Nat.mod_eq_of_lt (by omega : 0 + (m + 2) - 1 < m + 2), if_pos rfl]
    rw [show 0 + (m + 2) - 1 = m + 1 by omega, show m + 2 - (0 + 1) = m + 1 by omega, show m + 2 - (m + 1) = 1 by omega, Nat.sub_zero]
    rw [mul_div_assoc', ← sub_div, ← sub_div, div_eq_one_iff_eq hD]
    field_simp
    ring
  · rw [if_neg (by omega)]
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt hn) with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      obtain ⟨m, rfl⟩ : ∃ m, t = k + m + 3 := ⟨t - k - 3, by omega⟩
      have m1 : (k + 1 + 1) % (k + m + 3) = k + 2 := Nat.mod_eq_of_lt (by omega)
      have m2 : (k + 1 + (k + m + 3) - 1) % (k + m + 3) = k := by
        rw [show k + 1 + (k + m + 3) - 1 = k + (k + m + 3) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [m1, m2, show k + m + 3 - (k + 1) = m + 2 by omega, show k + m + 3 - (k + 2) = m + 1 by omega,
        show k + m + 3 - k = m + 3 by omega]
      rw [mul_div_assoc', ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      field_simp
      ring
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      subst h
      have m2 : (k + 1 + (k + 1 + 1) - 1) % (k + 1 + 1) = k := by
        rw [show k + 1 + (k + 1 + 1) - 1 = k + (k + 1 + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_self, m2, show k + 1 + 1 - (k + 1) = 1 by omega, show k + 1 + 1 - 0 = k + 2 by omega, show k + 1 + 1 - k = 2 by omega]
      rw [mul_div_assoc', ← sub_div, ← sub_div, div_eq_zero_iff]
      left
      field_simp
      ring

end circle

/-! ## The propagator is the derivative of the one-loop determinant -/

/-- The one-loop log-determinant of the circle of `t` sites, through the transfer matrix: `log(tr T_aᵗ − 2)`, `a = u + u⁻¹`. -/
def logDet (t : ℕ) (u : ℝ) : ℝ := Real.log ((RH.OneLoop.Tm (u + u⁻¹) ^ t).trace - 2)

theorem det_pos {t : ℕ} (ht : 0 < t) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < u ^ t + u⁻¹ ^ t - 2 := by
  have h1 : u ^ t < 1 := pow_lt_one₀ hu0.le hu1 ht.ne'
  have h2 : 0 < u ^ t := pow_pos hu0 t
  have e : u ^ t + u⁻¹ ^ t - 2 = (1 - u ^ t) ^ 2 / u ^ t := by rw [inv_pow]; field_simp; ring
  rw [e]
  exact div_pos (pow_pos (by linarith) 2) h2

/-- **Jacobi's formula**: `d/du log(tr T_aᵗ − 2) = t · G_t(0) · da/du`. The propagator at coincident points, summed over the `t` sites,
is the derivative of the one-loop free energy in the mass. -/
theorem jacobi {t : ℕ} (ht : 0 < t) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (logDet t) (t * circG u t 0 * (1 - u⁻¹ ^ 2)) u := by
  have hev : (fun v : ℝ => Real.log (v ^ t + v⁻¹ ^ t - 2)) =ᶠ[nhds u] logDet t := by
    filter_upwards [lt_mem_nhds hu0] with v hv
    unfold logDet
    rw [RH.OneLoop.trace_boost hv.ne' t]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev.symm
  have hD := det_pos ht hu0 hu1
  have hd := ((hasDerivAt_pow t u).add ((hasDerivAt_inv hu0.ne').pow t)).sub_const 2
  have hl := hd.log hD.ne'
  refine hl.congr_deriv ?_
  show (t * u ^ (t - 1) + t * u⁻¹ ^ (t - 1) * -(u ^ 2)⁻¹) / (u ^ t + u⁻¹ ^ t - 2) = _
  rw [div_eq_iff hD.ne']
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  unfold circG
  have hu : u ≠ 0 := hu0.ne'
  have h1 : 1 - u ^ (s + 1) ≠ 0 := by
    have := pow_lt_one₀ hu0.le hu1 (by omega : s + 1 ≠ 0); linarith
  have h2 : u⁻¹ - u ≠ 0 := by
    have : 1 < u⁻¹ := (one_lt_inv₀ hu0).2 hu1
    linarith
  have h4 : 1 - u ^ 2 ≠ 0 := by nlinarith
  simp only [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, inv_pow]
  field_simp
  ring

/-! ## Real time and the massless edge -/

/-- **The real-time propagator**: at `a = 2 cos θ`, `u = e^{iθ}`, the same `G` inverts `2 cos θ − S − S⁻¹`. -/
theorem feynman_real_time {θ : ℝ} (hθ : Real.sin θ ≠ 0) (n : ℤ) :
    (2 * Real.cos θ : ℂ) * lineG (Complex.exp (θ * Complex.I)) n - lineG (Complex.exp (θ * Complex.I)) (n + 1)
      - lineG (Complex.exp (θ * Complex.I)) (n - 1) = if n = 0 then 1 else 0 := by
  set E := Complex.exp (θ * Complex.I) with hE
  have hu : E ≠ 0 := Complex.exp_ne_zero _
  have hinv : E⁻¹ = Complex.exp (-θ * Complex.I) := by rw [hE, ← Complex.exp_neg, neg_mul]
  have hsum : E + E⁻¹ = 2 * Real.cos θ := by
    rw [hinv, Complex.ofReal_cos, Complex.cos]; ring
  have hdiff : E⁻¹ - E = -2 * Real.sin θ * Complex.I := by
    rw [hinv, Complex.ofReal_sin, Complex.sin]
    linear_combination (Complex.exp (-θ * Complex.I) - E) * Complex.I_sq
  rw [← hsum]
  refine line_green hu ?_ n
  rw [hdiff]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast hθ)) Complex.I_ne_zero

/-- Its value: `G(n) = e^{i|n|θ}/(−2i sin θ)`. -/
theorem feynman_value (θ : ℝ) (n : ℤ) :
    lineG (Complex.exp (θ * Complex.I)) n = Complex.exp (n.natAbs * (θ * Complex.I)) / (-2 * Real.sin θ * Complex.I) := by
  have hinv : (Complex.exp (θ * Complex.I))⁻¹ = Complex.exp (-θ * Complex.I) := by rw [← Complex.exp_neg, neg_mul]
  have hdiff : (Complex.exp (θ * Complex.I))⁻¹ - Complex.exp (θ * Complex.I) = -2 * Real.sin θ * Complex.I := by
    rw [hinv, Complex.ofReal_sin, Complex.sin]
    linear_combination (Complex.exp (-θ * Complex.I) - Complex.exp (θ * Complex.I)) * Complex.I_sq
  unfold lineG
  rw [hdiff, ← Complex.exp_nat_mul]

/-- **The massless edge**: at `a = 2`, the photon point `q + 1` of the tree at `q = 1`, the one-loop determinant `tr T₂ᵗ − 2` of the circle
vanishes: the constant is a zero mode, and there is no propagator on the circle. -/
theorem massless_edge (t : ℕ) : (RH.OneLoop.Tm (2 : ℝ) ^ t).trace - 2 = 0 := by
  have h := RH.OneLoop.trace_rotation 0 t
  simp only [Real.cos_zero, mul_one, mul_zero] at h
  rw [h]; ring

end RH.Propagator
