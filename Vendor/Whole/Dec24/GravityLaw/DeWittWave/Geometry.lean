import Vendor.Whole.Dec24.GravityLaw.Defs
import Vendor.Whole.Dec22.HartnollAdelic.AE3Walls
import Vendor.Whole.Dec21.BilliardBound.Table
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-!
# The DeWitt metric on three logarithmic scale factors, and polar coordinates on its cone

* `dewitt v = ∑ vᵢ² − (∑ vᵢ)²`, its matrix `dewittMetric`, of signature one minus, two plus (`dewitt_isLorentzianAt`), whose
  inverse form is `RH.WallLattice.pairD 3` (`inverse_dewitt_pairD`), the pairing in which the three walls are the simple
  roots of AE₃.
* `nappe`: the half of the cone `dewitt < 0` with `∑ vᵢ > 0`; the cone is it and its negative (`cone_eq`).
* `polar (s, x, y) = (β₁, β₂, β₃) s x y`, the coordinates of `RH.Vesica`, is a bijection of `{s > 0, y > 0}` onto the nappe,
  smooth with smooth inverse (`polar_bijOn`, `polar_contDiffOn`, `unpolar_contDiffOn`), and carries `{s > 0} × table` onto
  the chamber `0 < v₀ < v₁ < v₂` (`polar_chamber`).
* `pullback_dewitt`: in these coordinates the metric is `−2 ds² + 2 s² (dx² + dy²)/y²`.

On the proof path: the time variable `s` and the table's point `x + iy` are the polar coordinates of the DeWitt form, so the
Wheeler–DeWitt operator separates in them.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.DeWittWave

open RH.GravityLaw RH.Vesica
open RH.WallLattice (betaVec pairD)
open RH.BilliardBound (table)
open scoped BigOperators Matrix

/-! ## 1. The form and its metric -/

/-- The DeWitt form `∑ vᵢ² − (∑ vᵢ)²` on three logarithmic scale factors. -/
def dewitt (v : Coord 3) : ℝ := ∑ i, v i ^ 2 - (∑ i, v i) ^ 2

/-- The DeWitt form as a constant metric: `G_{ij} = δ_{ij} − 1`. -/
def dewittMetric : MetricField 3 := fun _ => Matrix.of fun i j => (if i = j then 1 else 0) - 1

/-- The metric's quadratic form is `dewitt`. -/
theorem quad_dewitt (p v : Coord 3) : quad dewittMetric p v = dewitt v := by
  simp [quad, dewittMetric, dewitt, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- **The inverse metric** is `G^{ij} = δ_{ij} − ½`. -/
theorem inverse_dewitt (p : Coord 3) :
    inverseMetric dewittMetric p = Matrix.of fun i j => (if i = j then 1 else 0) - 1 / 2 := by
  unfold inverseMetric
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dewittMetric, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

/-- **The inverse form is the pairing of walls** `RH.WallLattice.pairD 3`: the pairing in which Hartnoll–Yang's three walls
are the simple roots of AE₃ (`RH.WallLattice.ae3_gram`). -/
theorem inverse_dewitt_pairD (p : Coord 3) (a b : Fin 3 → ℚ) :
    (fun i => (a i : ℝ)) ⬝ᵥ (inverseMetric dewittMetric p *ᵥ fun i => (b i : ℝ)) = (pairD 3 a b : ℝ) := by
  rw [inverse_dewitt]
  simp [pairD, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  ring

/-- **The DeWitt metric is Lorentzian**: `(1, 1, 1)/√6` is timelike, `(1, −1, 0)/√2` and `(1, 1, −2)/√6` complete it to an
orthonormal frame. -/
theorem dewitt_isLorentzianAt (p : Coord 3) : IsLorentzianAt dewittMetric p := by
  have h2 : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h6 : (√6)⁻¹ * (√6)⁻¹ = 1 / 6 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have p2 : (√2)⁻¹ ≠ 0 := by positivity
  have p6 : (√6)⁻¹ ≠ 0 := by positivity
  generalize (√2)⁻¹ = a at h2 p2
  generalize (√6)⁻¹ = b at h6 p6
  refine ⟨?_, !![b, a, b; b, -a, b; b, 0, -2 * b], 0, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [dewittMetric]
  · rw [isUnit_iff_ne_zero, Matrix.det_fin_three]
    have : 6 * (b * b) * a ≠ 0 := by
      rw [h6]; simpa using p2
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    intro h
    apply this
    linear_combination h
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dewittMetric, Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
      | linear_combination (-6 : ℝ) * h6
      | linear_combination (2 : ℝ) * h2
      | linear_combination (6 : ℝ) * h6
      | ring

/-! ## 2. The cone -/

/-- One nappe of the open cone `dewitt < 0`: the half with `∑ vᵢ > 0`. -/
def nappe : Set (Coord 3) := {v | dewitt v < 0 ∧ 0 < ∑ i, v i}

/-- **The cone `dewitt < 0` is the nappe and its negative.** -/
theorem cone_eq : {v : Coord 3 | dewitt v < 0} = nappe ∪ {v | -v ∈ nappe} := by
  ext v
  simp only [nappe, dewitt, Set.mem_ofPred_eq, Set.mem_union, Fin.sum_univ_three, Pi.neg_apply]
  constructor
  · intro h
    rcases lt_trichotomy 0 (v 0 + v 1 + v 2) with h0 | h0 | h0
    · exact Or.inl ⟨h, h0⟩
    · rw [← h0] at h
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
    · exact Or.inr ⟨by nlinarith, by linarith⟩
  · rintro (h | h)
    · exact h.1
    · nlinarith [h.1]

/-- The two nappes are disjoint. -/
theorem nappe_disjoint : Disjoint nappe {v | -v ∈ nappe} := by
  rw [Set.disjoint_left]
  intro v h h'
  have h1 := h.2
  have h2 := h'.2
  simp only [Fin.sum_univ_three, Pi.neg_apply] at h1 h2
  linarith

theorem continuous_dewitt : Continuous dewitt := by
  unfold dewitt
  fun_prop

theorem isOpen_nappe : IsOpen nappe := by
  have h2 : IsOpen {v : Coord 3 | 0 < ∑ i, v i} := isOpen_lt continuous_const (by fun_prop)
  exact (isOpen_lt continuous_dewitt continuous_const).inter h2

theorem dewitt_eq (v : Coord 3) : dewitt v = -2 * (v 0 * v 1 + v 1 * v 2 + v 2 * v 0) := by
  simp only [dewitt, Fin.sum_univ_three]
  ring

theorem nappe_q {v : Coord 3} (h : v ∈ nappe) : 0 < v 0 * v 1 + v 1 * v 2 + v 2 * v 0 := by
  have := h.1
  rw [dewitt_eq] at this
  linarith

/-- On the nappe `v₀ + v₁ > 0`. -/
theorem nappe_add_pos {v : Coord 3} (h : v ∈ nappe) : 0 < v 0 + v 1 := by
  have hq := nappe_q h
  have hs := h.2
  rw [Fin.sum_univ_three] at hs
  by_contra hc
  rw [not_lt] at hc
  nlinarith [sq_nonneg (v 0 - v 1), mul_nonneg (neg_nonneg.2 hc) hs.le, sq_nonneg (v 0 + v 1)]

/-! ## 3. Polar coordinates -/

/-- The half space `s > 0`, `y > 0` of points `(s, x, y)`. -/
def polarDomain : Set (ℝ × ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2.2}

/-- `(s, x, y) ↦ (β₁, β₂, β₃) s x y`. -/
def polar (p : ℝ × ℝ × ℝ) : Coord 3 := betaVec p.1 p.2.1 p.2.2

/-- The time variable `s = √(v₀v₁ + v₁v₂ + v₂v₀)` of a point of the nappe. -/
def sOf (v : Coord 3) : ℝ := √(v 0 * v 1 + v 1 * v 2 + v 2 * v 0)

/-- `x = v₀/(v₀ + v₁)`. -/
def xOf (v : Coord 3) : ℝ := v 0 / (v 0 + v 1)

/-- `y = s/(v₀ + v₁)`. -/
def yOf (v : Coord 3) : ℝ := sOf v / (v 0 + v 1)

/-- The inverse coordinates `v ↦ (s, x, y)`. -/
def unpolar (v : Coord 3) : ℝ × ℝ × ℝ := (sOf v, xOf v, yOf v)

@[simp] theorem betaVec_zero (s x y : ℝ) : betaVec s x y 0 = s * x / y := rfl
@[simp] theorem betaVec_one (s x y : ℝ) : betaVec s x y 1 = s * (1 - x) / y := rfl
@[simp] theorem betaVec_two (s x y : ℝ) : betaVec s x y 2 = s * (x * (x - 1) + y ^ 2) / y := rfl

/-- **`dewitt (β₁, β₂, β₃) = −2s²`** (`RH.TurokRecent.beta_dewitt`): `s` is the DeWitt radius up to `√2`. -/
theorem dewitt_betaVec {s x y : ℝ} (hy : y ≠ 0) : dewitt (betaVec s x y) = -2 * s ^ 2 := by
  rw [dewitt_eq, ← RH.TurokRecent.beta_dewitt (s := s) (x := x) hy]
  rfl

theorem betaVec_mem {s x y : ℝ} (hs : 0 < s) (hy : 0 < y) : betaVec s x y ∈ nappe := by
  refine ⟨?_, ?_⟩
  · rw [dewitt_betaVec hy.ne']
    nlinarith [sq_pos_of_pos hs]
  · rw [Fin.sum_univ_three, betaVec_zero, betaVec_one, betaVec_two]
    have : s * x / y + s * (1 - x) / y + s * (x * (x - 1) + y ^ 2) / y =
        s * ((x - 1 / 2) ^ 2 + 3 / 4 + y ^ 2) / y := by ring
    rw [this]
    positivity

theorem polar_mapsTo : Set.MapsTo polar polarDomain nappe := fun _ hp => betaVec_mem hp.1 hp.2

theorem sOf_pos {v : Coord 3} (h : v ∈ nappe) : 0 < sOf v := Real.sqrt_pos.2 (nappe_q h)

theorem yOf_pos {v : Coord 3} (h : v ∈ nappe) : 0 < yOf v := div_pos (sOf_pos h) (nappe_add_pos h)

theorem unpolar_mapsTo : Set.MapsTo unpolar nappe polarDomain := fun _ h => ⟨sOf_pos h, yOf_pos h⟩

theorem sOf_betaVec {s x y : ℝ} (hs : 0 < s) (hy : 0 < y) : sOf (betaVec s x y) = s := by
  have h : betaVec s x y 0 * betaVec s x y 1 + betaVec s x y 1 * betaVec s x y 2 +
      betaVec s x y 2 * betaVec s x y 0 = s ^ 2 := RH.TurokRecent.beta_dewitt hy.ne'
  rw [sOf, h, Real.sqrt_sq hs.le]

theorem betaVec_add {s x y : ℝ} : betaVec s x y 0 + betaVec s x y 1 = s / y := by
  rw [betaVec_zero, betaVec_one]
  ring

theorem xOf_betaVec {s x y : ℝ} (hs : 0 < s) (hy : 0 < y) : xOf (betaVec s x y) = x := by
  rw [xOf, betaVec_add, betaVec_zero]
  field_simp

theorem yOf_betaVec {s x y : ℝ} (hs : 0 < s) (hy : 0 < y) : yOf (betaVec s x y) = y := by
  rw [yOf, betaVec_add, sOf_betaVec hs hy]
  field_simp

theorem unpolar_polar : Set.LeftInvOn unpolar polar polarDomain := by
  rintro ⟨s, x, y⟩ ⟨hs, hy⟩
  simp only at hs hy
  show (sOf (betaVec s x y), xOf (betaVec s x y), yOf (betaVec s x y)) = _
  rw [sOf_betaVec hs hy, xOf_betaVec hs hy, yOf_betaVec hs hy]

theorem betaVec_unpolar {v : Coord 3} (h : v ∈ nappe) : betaVec (sOf v) (xOf v) (yOf v) = v := by
  have h1 := sOf_pos h
  have h2 := nappe_add_pos h
  have h3 : sOf v ^ 2 = v 0 * v 1 + v 1 * v 2 + v 2 * v 0 := Real.sq_sqrt (nappe_q h).le
  have h1' := h1.ne'
  have h2' := h2.ne'
  funext i
  fin_cases i
  · show sOf v * xOf v / yOf v = v 0
    unfold xOf yOf
    field_simp
  · show sOf v * (1 - xOf v) / yOf v = v 1
    unfold xOf yOf
    field_simp
    ring
  · show sOf v * (xOf v * (xOf v - 1) + yOf v ^ 2) / yOf v = v 2
    unfold xOf yOf
    field_simp
    rw [h3]
    ring

theorem polar_unpolar : Set.RightInvOn unpolar polar nappe := fun _ h => betaVec_unpolar h

/-- **Polar coordinates**: `(s, x, y) ↦ (β₁, β₂, β₃) s x y` is a bijection of `{s > 0, y > 0}` onto the nappe. -/
theorem polar_bijOn : Set.BijOn polar polarDomain nappe :=
  Set.InvOn.bijOn ⟨unpolar_polar, polar_unpolar⟩ polar_mapsTo unpolar_mapsTo

/-- The coordinates are smooth on `{s > 0, y > 0}`. -/
theorem polar_contDiffOn : ContDiffOn ℝ ⊤ polar polarDomain := by
  rw [contDiffOn_pi]
  intro i
  have hy : ∀ p ∈ polarDomain, p.2.2 ≠ 0 := fun p hp => hp.2.ne'
  fin_cases i
  · exact ContDiffOn.div (by fun_prop) (by fun_prop) hy
  · exact ContDiffOn.div (by fun_prop) (by fun_prop) hy
  · exact ContDiffOn.div (by fun_prop) (by fun_prop) hy

theorem sOf_contDiffOn : ContDiffOn ℝ ⊤ sOf nappe :=
  ContDiffOn.sqrt (by fun_prop) fun _ h => (nappe_q h).ne'

/-- The inverse coordinates are smooth on the nappe. -/
theorem unpolar_contDiffOn : ContDiffOn ℝ ⊤ unpolar nappe := by
  have h : ∀ v ∈ nappe, v 0 + v 1 ≠ 0 := fun v hv => (nappe_add_pos hv).ne'
  exact sOf_contDiffOn.prodMk ((ContDiffOn.div (by fun_prop) (by fun_prop) h).prodMk
    (sOf_contDiffOn.div (by fun_prop) h))

/-! ## 4. The chamber -/

/-- The open chamber of the three walls: `0 < β₁ < β₂ < β₃`. -/
def chamber : Set (Coord 3) := {v | 0 < v 0 ∧ v 0 < v 1 ∧ v 1 < v 2}

theorem isOpen_chamber : IsOpen chamber := by
  have h0 : IsOpen {v : Coord 3 | 0 < v 0} := isOpen_lt continuous_const (by fun_prop)
  have h1 : IsOpen {v : Coord 3 | v 0 < v 1} := isOpen_lt (by fun_prop) (by fun_prop)
  have h2 : IsOpen {v : Coord 3 | v 1 < v 2} := isOpen_lt (by fun_prop) (by fun_prop)
  exact h0.inter (h1.inter h2)

/-- The chamber lies in the nappe. -/
theorem chamber_subset : chamber ⊆ nappe := by
  rintro v ⟨h0, h1, h2⟩
  have h1' : 0 < v 1 := h0.trans h1
  have h2' : 0 < v 2 := h1'.trans h2
  refine ⟨?_, ?_⟩
  · rw [dewitt_eq]
    nlinarith [mul_pos h0 h1', mul_pos h1' h2', mul_pos h2' h0]
  · rw [Fin.sum_univ_three]
    positivity

/-- In polar coordinates the chamber's inequalities are the table's. -/
theorem betaVec_mem_chamber {s x y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    betaVec s x y ∈ chamber ↔ (x, y) ∈ table := by
  have hsy : 0 < s / y := div_pos hs hy
  have e0 : betaVec s x y 0 = s / y * x := by rw [betaVec_zero]; ring
  have e1 : betaVec s x y 1 = s / y * (1 - x) := by rw [betaVec_one]; ring
  have e2 : betaVec s x y 2 = s / y * (x * (x - 1) + y ^ 2) := by rw [betaVec_two]; ring
  simp only [chamber, table, Set.mem_ofPred_eq, e0, e1, e2, mul_pos_iff_of_pos_left hsy, mul_lt_mul_iff_right₀ hsy]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, by linarith, hy, by nlinarith⟩
  · rintro ⟨h0, h1, -, h2⟩
    exact ⟨h0, by linarith, by nlinarith⟩

/-- **`{s > 0}` times the table maps onto the open chamber** cut out by the walls `β₁ = 0`, `β₁ = β₂`, `β₂ = β₃`. -/
theorem polar_chamber : Set.BijOn polar (Set.Ioi (0 : ℝ) ×ˢ table) chamber := by
  refine ⟨?_, polar_bijOn.injOn.mono ?_, ?_⟩
  · rintro ⟨s, x, y⟩ ⟨hs, ht⟩
    exact (betaVec_mem_chamber hs ht.2.2.1).2 ht
  · rintro ⟨s, x, y⟩ ⟨hs, ht⟩
    exact ⟨hs, ht.2.2.1⟩
  · intro v hv
    have hn := chamber_subset hv
    refine ⟨unpolar v, ⟨sOf_pos hn, ?_⟩, betaVec_unpolar hn⟩
    refine (betaVec_mem_chamber (sOf_pos hn) (yOf_pos hn)).1 ?_
    rw [betaVec_unpolar hn]
    exact hv

/-- The chamber is not empty: `(1, 2, 3)`. -/
theorem chamber_nonempty : chamber.Nonempty := ⟨![1, 2, 3], by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num⟩

/-- The three walls in polar coordinates are the three sides of the table: `β₁ = 0`, `β₁ = β₂`, `β₂ = β₃` are `x = 0`,
`x = ½`, `x² + y² = 1` (`RH.Vesica.β₁_eq_zero_iff`, `β₁_eq_β₂_iff`, `β₂_eq_β₃_iff`). -/
theorem walls_iff {s x y : ℝ} (hs : 0 < s) (hy : 0 < y) :
    (betaVec s x y 0 = 0 ↔ x = 0) ∧ (betaVec s x y 0 = betaVec s x y 1 ↔ x = 1 / 2) ∧
      (betaVec s x y 1 = betaVec s x y 2 ↔ x ^ 2 + y ^ 2 = 1) :=
  ⟨β₁_eq_zero_iff hs.ne' hy.ne', β₁_eq_β₂_iff hs.ne' hy.ne', β₂_eq_β₃_iff hs.ne' hy.ne'⟩

end RH.GravityLaw.DeWittWave
