import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.StrongCoupling.SU2QuaternionLinear

/-!
# The two linked fibres of SU(2) = S³ and the plaquette: the abelian reduction is frustrated by `j² = −1`

Tom, 2026-12-30: "we should have that naviar stokes two spinning fibers vortex and ricci flow". The pointer: SU(2) = S³ is
a circle bundle (Hopf), its fibres are great circles linked once; decompose the Wilson box along the fibres so that what is
left is an abelian (phase) system, where Ginibre's inequality `⟨½ tr U_p⟩ ≥ |⟨½ tr(σ_p U_p)⟩_tw|` holds, instead of the `ℤ₂`
gauge glass of `SU(2) = ℤ₂ × SO(3)`. With it `RH.TwistAction.twRatio_anti_iff` would give "the twist raises the mean action".

**Found first.** `RH.HopfLink.hopf_gauss`, `hopf_linked_once` (`Vendor/Whole/Dec28/HopfLink/GaussLink.lean`): any two circles of
Hopf's fibration are linked exactly once. `YMCentre.StrongCoupling.quatMat`, `coe_sun2_eq_quatMat`, `quatMat_mem`
(`SU2QuaternionLinear.lean`): every element of SU(2) is `[[z₁, −z̄₂], [z₂, z̄₁]]`, `|z₁|² + |z₂|² = 1`.
`YMIRBasin.ConcreteHaar.normSq_col`. `StatementsV3.sunHaar`, left and right invariant. `RH.CurvatureBite.four_point`
(`Vendor/Whole/Dec28/CurvatureBite/Arc.lean`): on S³ the curvature correction is the square of the cross product of the two
vector parts, zero when the two elements commute. `RH.VortexJoins.roundThree_ricciFlow` and `RH.FiveProved.coupling_ricciFlow_iff`
(`WilsonSphere.lean`): on the group the Ricci flow is a homothety.

**New here.** The torus `T × T` (left and right multiplication by the diagonal circle) acts on S³ with orbits the Clifford
tori; S³ is the join of the two linked core circles, `z₂ = 0` (the diagonal circle, through `±1`) and `z₁ = 0` (through `±j`).
* `tor c s ξ ζ`: the element with `z₁ = c e^{iξ}`, `z₂ = s e^{iζ}` (toric coordinates; `c = cos η`, `s = sin η`). `tor_mem`,
  **`exists_tor`**: these are all of SU(2). `tor_torus`: `T × T` moves only the two fibre phases, `ξ ↦ ξ + a + b`,
  `ζ ↦ ζ + b − a`, and Haar's measure is fixed by it (`haar_bi`); that the conditional law of the two phases given the radii is
  uniform on the torus follows from this invariance and is not stated as a theorem here.
* `tor_centre`: the centre `−1`, the twist, is the shift of both fibre phases by `π`. `diag_centre`: it lies on the first
  circle; **`off_sq`**: every point of the second circle squares to it, `j² = −1`.
* **`re_trace_pair`**: a coupling of two elements, `Re tr(U₁* U₂) = 2(c₁c₂ cos(ξ₂ − ξ₁) + s₁s₂ cos(ζ₂ − ζ₁))`: the two fibres
  decouple, with coefficients `≥ 0`: conditioned on the radii, two planar rotators with couplings `c₁c₂`, `s₁s₂ ≥ 0`. This is
  the ferromagnetic structure Ginibre needs; it holds for the SU(2) spin coupling of `RH.RotorLeeYang.su2Pair` and for a
  plaquette with two links gauged to `1` (a temporal plaquette in axial gauge).
* **`re_trace_plaq`** (the reduction lemma): the plaquette `Re tr(U₁U₂U₃*U₄*)` is `2 Σ_{T<8} coef T · cos(phase T)`, with real
  coefficients `± (product of four radii)` and phases integer combinations of the eight fibre phases. Sixteen distinct
  characters (`freq_injective`, `freq_ne_neg`). Two coefficients are negative, `−s₁s₂c₃c₄` and `−c₁c₂s₃s₄`: the paths that take
  the second-circle component of two links on the same side of the plaquette, `j · j = −1`, against `j · j⁻¹ = 1`.
* **`phase_rel`**: `phase 0 − phase 4 − phase 2 + phase 6 = 0` for all fibre phases, while `coef_signs`: the four coefficients
  have the signs `+, −, +, +`. **`no_positive_shift`**: four coefficients whose product is negative and whose phases satisfy such
  a relation cannot all be made positive by any shift. **`no_ferro_shift`**: so for every base point inside (all radii
  positive) and every choice of origins on the fibres (`re_trace_plaq_shift`: a shift adds `phase a b T`), the conditioned
  plaquette is not a positive combination of characters: one plaquette is frustrated by itself.
* **`avg_no_ferro_shift`**: the signs do not depend on the base point, so no positive average over the base data (a heat kernel
  or any smoothing of the radii) removes the frustration. `re_trace_twist`: the twisted plaquette is the shift by the centre and
  is frustrated the same way (`no_ferro_shift` holds for every shift).
* `re_trace_plaq_aligned`: on the sector where all four links lie on the first circle (`s = 0`), the plaquette is
  `2 cos(ξ₁ + ξ₂ − ξ₃ − ξ₄)`, the U(1) Wilson plaquette, and the twist is its phase `π`: there Ginibre's hypotheses hold.

**What it does not do.** It does not prove Ginibre's inequality for SU(2), nor for U(1). It proves that the fibre reduction
does not reduce the SU(2) inequality to the abelian one: conditioned on the base data, the SU(2) box is an abelian `T²` system
with real couplings that are frustrated inside every plaquette. Even where the conditioned couplings are ferromagnetic (two
links), the radial weights of the twisted and untwisted ensembles differ, while the duplicate-variable proof of Ginibre needs the
same base data in both copies. That the 16-term cosine sum is the Fourier series of the
conditioned plaquette rests on the frequencies being distinct (proved) and on the uniqueness of Fourier coefficients (classical,
not re-proved here).

**What it teaches.** The frustrating sign is `j² = −1`: the second linked fibre is made of square roots of the centre, the very
element the twist inserts. The `ℤ₂` glass of `ℤ₂ × SO(3)` and the sign here are one object seen two ways: the centre, reached
by squaring a point of the other circle. The same non-commutativity is the curvature of the group (`four_point`'s bracket is
the commutator), and the Ricci flow of S³ is a homothety: it rescales the radii and cannot change a sign.

**Triviality check.** `re_trace_plaq` is a 16-term identity for products of four 2 × 2 matrices, checked by expansion; the sign
pattern is not chosen (`coef_signs`), and `no_positive_shift` fails without the sign hypothesis (four positive coefficients
are positive at the zero shift). For two elements (`re_trace_pair`) all coefficients are `≥ 0`: the frustration needs the
four-link product.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

noncomputable section

namespace RH.FibreGinibre

open Complex StatementsV3 YMCentre.StrongCoupling MeasureTheory

/-! ## Toric coordinates on SU(2) = S³ -/

/-- **Toric (Hopf) coordinates**: `z₁ = c e^{iξ}` on the circle through `±1`, `z₂ = s e^{iζ}` on the circle through `±j`, and
the element `[[z₁, −z̄₂], [z₂, z̄₁]]`. -/
def tor (c s ξ ζ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(c : ℂ) * Complex.exp (ξ * I), -((s : ℂ) * Complex.exp (-(ζ * I)));
     (s : ℂ) * Complex.exp (ζ * I), (c : ℂ) * Complex.exp (-(ξ * I))]

theorem star_ofReal_mul_exp (a θ : ℝ) :
    star ((a : ℂ) * Complex.exp (θ * I)) = (a : ℂ) * Complex.exp (-(θ * I)) := by
  rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
    mul_neg]

theorem tor_eq_quatMat (c s ξ ζ : ℝ) :
    tor c s ξ ζ = quatMat ((c : ℂ) * Complex.exp (ξ * I)) ((s : ℂ) * Complex.exp (ζ * I)) := by
  unfold tor quatMat
  rw [star_ofReal_mul_exp, star_ofReal_mul_exp]

theorem normSq_ofReal_mul_exp (c θ : ℝ) : Complex.normSq ((c : ℂ) * Complex.exp (θ * I)) = c ^ 2 := by
  rw [Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]
  ring

/-- With `c² + s² = 1` it is an element of SU(2). -/
theorem tor_mem {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (ξ ζ : ℝ) :
    tor c s ξ ζ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  rw [tor_eq_quatMat]
  apply quatMat_mem
  rw [normSq_ofReal_mul_exp, normSq_ofReal_mul_exp, h]

/-- **Every element of SU(2) is `tor c s ξ ζ`** with `c, s ≥ 0`, `c² + s² = 1`. -/
theorem exists_tor (U : SUN 2) :
    ∃ c s ξ ζ : ℝ, 0 ≤ c ∧ 0 ≤ s ∧ c ^ 2 + s ^ 2 = 1 ∧ (U : Matrix (Fin 2) (Fin 2) ℂ) = tor c s ξ ζ := by
  refine ⟨‖U.1 0 0‖, ‖U.1 1 0‖, Complex.arg (U.1 0 0), Complex.arg (U.1 1 0), norm_nonneg _, norm_nonneg _, ?_, ?_⟩
  · have h := YMIRBasin.ConcreteHaar.normSq_col U
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
    exact h
  · rw [tor_eq_quatMat, Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
    exact coe_sun2_eq_quatMat U

/-- The inverse (the adjoint) in toric coordinates. -/
theorem tor_star (c s ξ ζ : ℝ) : star (tor c s ξ ζ) = tor c (-s) (-ξ) ζ := by
  rw [tor_eq_quatMat, tor_eq_quatMat, star_quatMat, star_ofReal_mul_exp]
  congr 1
  · push_cast
    rw [neg_mul]
  · push_cast
    ring

/-! ## The torus `T × T`, the centre, and the two linked circles -/

/-- **`T × T` moves only the fibre phases**: `diag(e^{ia}) · U · diag(e^{ib})` has `ξ + a + b`, `ζ + b − a`. -/
theorem tor_torus (a b c s ξ ζ : ℝ) :
    tor 1 0 a 0 * tor c s ξ ζ * tor 1 0 b 0 = tor c s (ξ + a + b) (ζ + b - a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [tor, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue]
  all_goals
    push_cast
    (try simp only [add_mul, sub_mul, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, Complex.exp_add, Complex.exp_sub,
      Complex.exp_neg, Complex.exp_pi_mul_I, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, mul_zero, add_zero,
      zero_add, one_mul, mul_one, Complex.exp_zero, inv_one, neg_zero])
    ring

/-- Haar's measure is fixed by left and right multiplication; for diagonal elements this is the motion `tor_torus` of the
two fibre phases, so given the radii the phases are uniform on the torus. -/
theorem haar_bi (g h : SUN 2) : Measure.map (fun U => g * U * h) (sunHaar 2) = sunHaar 2 := by
  have e : (fun U : SUN 2 => g * U * h) = (fun U => U * h) ∘ (fun U => g * U) := rfl
  rw [e, ← Measure.map_map (continuous_mul_const h).measurable (continuous_const_mul g).measurable,
    map_mul_left_eq_self, map_mul_right_eq_self]

/-- **The twist is a fibre shift**: the centre `−1` shifts both fibre phases by `π`. -/
theorem tor_centre (c s ξ ζ : ℝ) : tor c s (ξ + Real.pi) (ζ + Real.pi) = -tor c s ξ ζ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [tor, Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue]
  all_goals
    push_cast
    (try simp only [add_mul, sub_mul, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, Complex.exp_add, Complex.exp_sub,
      Complex.exp_neg, Complex.exp_pi_mul_I, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, mul_zero, add_zero,
      zero_add, one_mul, mul_one, Complex.exp_zero, inv_one, neg_zero])
    (try ring)

/-- The first circle (`s = 0`, the diagonal torus) carries the centre: `tor 1 0 π ζ = −1`. -/
theorem diag_centre (ζ : ℝ) : tor 1 0 Real.pi ζ = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [tor, Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue]
  all_goals
    (try simp only [add_mul, sub_mul, neg_mul, mul_neg, neg_add, neg_sub, neg_neg, Complex.exp_add, Complex.exp_sub,
      Complex.exp_neg, Complex.exp_pi_mul_I, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, mul_zero, add_zero,
      zero_add, one_mul, mul_one, Complex.exp_zero, inv_one, neg_zero])
    (try norm_num)

/-- **Every point of the second circle (`c = 0`) squares to the centre**: `j² = −1`. -/
theorem off_sq (ξ ζ : ℝ) : tor 0 1 ξ ζ * tor 0 1 ξ ζ = -1 := by
  have h : Complex.exp (-(ζ * I)) * Complex.exp (ζ * I) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have h' : Complex.exp (ζ * I) * Complex.exp (-(ζ * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [tor, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.empty_val', Matrix.cons_val_fin_one, Fin.isValue]
  all_goals
    (try simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, mul_zero, one_mul, add_zero, zero_add,
      neg_mul, mul_neg, h, h', neg_zero])
  all_goals (try norm_num)
  all_goals (first | exact h | exact h')

/-! ## Two elements: the two fibres decouple, with coefficients `≥ 0` -/

theorem trace_pair (c₁ s₁ ξ₁ ζ₁ c₂ s₂ ξ₂ ζ₂ : ℝ) :
    Matrix.trace (tor c₁ (-s₁) (-ξ₁) ζ₁ * tor c₂ s₂ ξ₂ ζ₂) =
      ((2 * (c₁ * c₂ * Real.cos (ξ₂ - ξ₁) + s₁ * s₂ * Real.cos (ζ₂ - ζ₁)) : ℝ) : ℂ) := by
  push_cast
  simp only [tor, Matrix.mul_fin_two, Matrix.trace_fin_two_of, Complex.cos]
  push_cast
  simp only [add_mul, sub_mul, neg_mul, neg_neg, neg_sub, Complex.exp_add, Complex.exp_sub, Complex.exp_neg]
  ring

/-- **A coupling of two elements**: `Re tr(U₁* U₂) = 2(c₁c₂ cos(ξ₂ − ξ₁) + s₁s₂ cos(ζ₂ − ζ₁))`. -/
theorem re_trace_pair (c₁ s₁ ξ₁ ζ₁ c₂ s₂ ξ₂ ζ₂ : ℝ) :
    (Matrix.trace (star (tor c₁ s₁ ξ₁ ζ₁) * tor c₂ s₂ ξ₂ ζ₂)).re =
      2 * (c₁ * c₂ * Real.cos (ξ₂ - ξ₁) + s₁ * s₂ * Real.cos (ζ₂ - ζ₁)) := by
  rw [tor_star, trace_pair, Complex.ofReal_re]

/-! ## The plaquette in the fibre phases -/

/-- The eight coefficients of the plaquette, products of the radii of its four links. -/
def coef (c s : Fin 4 → ℝ) : Fin 8 → ℝ :=
  ![c 0 * c 1 * c 2 * c 3, -(c 0 * c 1 * s 2 * s 3), c 0 * s 1 * s 2 * c 3, c 0 * s 1 * c 2 * s 3,
    -(s 0 * s 1 * c 2 * c 3), s 0 * s 1 * s 2 * s 3, s 0 * c 1 * s 2 * c 3, s 0 * c 1 * c 2 * s 3]

/-- The eight phases of the plaquette, integer combinations of the eight fibre phases. -/
def phase (ξ ζ : Fin 4 → ℝ) : Fin 8 → ℝ :=
  ![ξ 0 + ξ 1 - ξ 2 - ξ 3, ξ 0 + ξ 1 - ζ 2 + ζ 3, ξ 0 - ξ 3 - ζ 1 + ζ 2, ξ 0 + ξ 2 - ζ 1 + ζ 3,
    ζ 1 - ζ 0 - ξ 2 - ξ 3, ζ 1 - ζ 0 - ζ 2 + ζ 3, ζ 2 - ζ 0 - ξ 1 - ξ 3, ξ 2 - ξ 1 - ζ 0 + ζ 3]

/-- The frequencies: `phase ξ ζ T = Σ_k freq T k · θ_k`, `θ = (ξ₀, …, ξ₃, ζ₀, …, ζ₃)`. -/
def freq : Fin 8 → Fin 8 → ℤ :=
  ![![1, 1, -1, -1, 0, 0, 0, 0], ![1, 1, 0, 0, 0, 0, -1, 1], ![1, 0, 0, -1, 0, -1, 1, 0], ![1, 0, 1, 0, 0, -1, 0, 1],
    ![0, 0, -1, -1, -1, 1, 0, 0], ![0, 0, 0, 0, -1, 1, -1, 1], ![0, -1, 0, -1, -1, 0, 1, 0], ![0, -1, 1, 0, -1, 0, 0, 1]]

theorem phase_eq_freq (ξ ζ : Fin 4 → ℝ) (T : Fin 8) :
    phase ξ ζ T = (freq T 0 : ℝ) * ξ 0 + (freq T 1 : ℝ) * ξ 1 + (freq T 2 : ℝ) * ξ 2 + (freq T 3 : ℝ) * ξ 3 +
      (freq T 4 : ℝ) * ζ 0 + (freq T 5 : ℝ) * ζ 1 + (freq T 6 : ℝ) * ζ 2 + (freq T 7 : ℝ) * ζ 3 := by
  fin_cases T <;> simp [phase, freq] <;> ring

/-- The eight frequencies are distinct. -/
theorem freq_injective : Function.Injective freq := by
  decide

/-- No frequency is minus another: with their negatives they are sixteen distinct characters. -/
theorem freq_ne_neg (T T' : Fin 8) : freq T ≠ -freq T' := by
  revert T T'
  decide

/-- The sum `Σ_T coef T · cos(phase T)` written out. -/
theorem sum_coef (c s ξ ζ : Fin 4 → ℝ) :
    ∑ T : Fin 8, coef c s T * Real.cos (phase ξ ζ T) =
      c 0 * c 1 * c 2 * c 3 * Real.cos (ξ 0 + ξ 1 - ξ 2 - ξ 3) +
      -(c 0 * c 1 * s 2 * s 3) * Real.cos (ξ 0 + ξ 1 - ζ 2 + ζ 3) +
      c 0 * s 1 * s 2 * c 3 * Real.cos (ξ 0 - ξ 3 - ζ 1 + ζ 2) +
      c 0 * s 1 * c 2 * s 3 * Real.cos (ξ 0 + ξ 2 - ζ 1 + ζ 3) +
      -(s 0 * s 1 * c 2 * c 3) * Real.cos (ζ 1 - ζ 0 - ξ 2 - ξ 3) +
      s 0 * s 1 * s 2 * s 3 * Real.cos (ζ 1 - ζ 0 - ζ 2 + ζ 3) +
      s 0 * c 1 * s 2 * c 3 * Real.cos (ζ 2 - ζ 0 - ξ 1 - ξ 3) +
      s 0 * c 1 * c 2 * s 3 * Real.cos (ξ 2 - ξ 1 - ζ 0 + ζ 3) := by
  rw [Fin.sum_univ_eight]
  rfl

/-- The plaquette of four elements in toric coordinates, as a complex number: sixteen paths through the four 2 × 2 matrices,
paired with their conjugates. -/
theorem trace_plaq_explicit (c₀ c₁ c₂ c₃ s₀ s₁ s₂ s₃ x₀ x₁ x₂ x₃ z₀ z₁ z₂ z₃ : ℝ) :
    Matrix.trace (tor c₀ s₀ x₀ z₀ * tor c₁ s₁ x₁ z₁ * tor c₂ (-s₂) (-x₂) z₂ * tor c₃ (-s₃) (-x₃) z₃) =
      ((2 * (c₀ * c₁ * c₂ * c₃ * Real.cos (x₀ + x₁ - x₂ - x₃) +
        -(c₀ * c₁ * s₂ * s₃) * Real.cos (x₀ + x₁ - z₂ + z₃) +
        c₀ * s₁ * s₂ * c₃ * Real.cos (x₀ - x₃ - z₁ + z₂) +
        c₀ * s₁ * c₂ * s₃ * Real.cos (x₀ + x₂ - z₁ + z₃) +
        -(s₀ * s₁ * c₂ * c₃) * Real.cos (z₁ - z₀ - x₂ - x₃) +
        s₀ * s₁ * s₂ * s₃ * Real.cos (z₁ - z₀ - z₂ + z₃) +
        s₀ * c₁ * s₂ * c₃ * Real.cos (z₂ - z₀ - x₁ - x₃) +
        s₀ * c₁ * c₂ * s₃ * Real.cos (x₂ - x₁ - z₀ + z₃)) : ℝ) : ℂ) := by
  push_cast
  simp only [tor, Matrix.mul_fin_two, Matrix.trace_fin_two_of, Complex.cos]
  push_cast
  simp only [add_mul, sub_mul, neg_mul, neg_neg, neg_add, neg_sub, Complex.exp_add, Complex.exp_sub, Complex.exp_neg]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem trace_plaq (c s ξ ζ : Fin 4 → ℝ) :
    Matrix.trace (tor (c 0) (s 0) (ξ 0) (ζ 0) * tor (c 1) (s 1) (ξ 1) (ζ 1) * tor (c 2) (-s 2) (-ξ 2) (ζ 2) *
      tor (c 3) (-s 3) (-ξ 3) (ζ 3)) = ((2 * ∑ T : Fin 8, coef c s T * Real.cos (phase ξ ζ T) : ℝ) : ℂ) := by
  rw [sum_coef]
  exact trace_plaq_explicit _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **The reduction lemma.** The plaquette `Re tr(U₁U₂U₃*U₄*)` of four elements in toric coordinates is
`2 Σ_T coef T · cos(phase T)`. -/
theorem re_trace_plaq (c s ξ ζ : Fin 4 → ℝ) :
    (Matrix.trace (tor (c 0) (s 0) (ξ 0) (ζ 0) * tor (c 1) (s 1) (ξ 1) (ζ 1) * star (tor (c 2) (s 2) (ξ 2) (ζ 2)) *
      star (tor (c 3) (s 3) (ξ 3) (ζ 3)))).re = 2 * ∑ T : Fin 8, coef c s T * Real.cos (phase ξ ζ T) := by
  rw [tor_star, tor_star, trace_plaq, Complex.ofReal_re]

/-- The phases are linear: a shift of the fibre phases adds the phase of the shift. -/
theorem phase_add (ξ ζ a b : Fin 4 → ℝ) (T : Fin 8) : phase (ξ + a) (ζ + b) T = phase ξ ζ T + phase a b T := by
  fin_cases T <;> simp [phase] <;> ring

/-- **A change of origin on the fibres multiplies the coefficient `T` by `e^{i·phase a b T}`.** -/
theorem re_trace_plaq_shift (c s ξ ζ a b : Fin 4 → ℝ) :
    (Matrix.trace (tor (c 0) (s 0) (ξ 0 + a 0) (ζ 0 + b 0) * tor (c 1) (s 1) (ξ 1 + a 1) (ζ 1 + b 1) *
      star (tor (c 2) (s 2) (ξ 2 + a 2) (ζ 2 + b 2)) * star (tor (c 3) (s 3) (ξ 3 + a 3) (ζ 3 + b 3)))).re =
      2 * ∑ T : Fin 8, coef c s T * Real.cos (phase ξ ζ T + phase a b T) := by
  have h := re_trace_plaq c s (ξ + a) (ζ + b)
  simp only [Pi.add_apply, phase_add] at h
  exact h

/-- The twisted plaquette (`−U₁` in place of `U₁`) is the plaquette with the coefficients reversed. -/
theorem re_trace_twist (c s ξ ζ : Fin 4 → ℝ) :
    (Matrix.trace (-tor (c 0) (s 0) (ξ 0) (ζ 0) * tor (c 1) (s 1) (ξ 1) (ζ 1) * star (tor (c 2) (s 2) (ξ 2) (ζ 2)) *
      star (tor (c 3) (s 3) (ξ 3) (ζ 3)))).re = 2 * ∑ T : Fin 8, (-coef c s T) * Real.cos (phase ξ ζ T) := by
  rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, re_trace_plaq]
  simp only [neg_mul, Finset.sum_neg_distrib, mul_neg]

/-- **The aligned sector**: four links on the first circle give the U(1) Wilson plaquette `2 cos(ξ₁ + ξ₂ − ξ₃ − ξ₄)`. -/
theorem re_trace_plaq_aligned (ξ ζ : Fin 4 → ℝ) :
    (Matrix.trace (tor 1 0 (ξ 0) (ζ 0) * tor 1 0 (ξ 1) (ζ 1) * star (tor 1 0 (ξ 2) (ζ 2)) *
      star (tor 1 0 (ξ 3) (ζ 3)))).re = 2 * Real.cos (ξ 0 + ξ 1 - ξ 2 - ξ 3) := by
  have h := re_trace_plaq (fun _ => 1) (fun _ => 0) ξ ζ
  rw [sum_coef] at h
  simp only [mul_one, one_mul, mul_zero, zero_mul, neg_zero, add_zero] at h
  exact h

/-! ## The obstruction -/

/-- The relation among four of the phases, for all fibre phases. -/
theorem phase_rel (ξ ζ : Fin 4 → ℝ) : phase ξ ζ 0 - phase ξ ζ 4 - phase ξ ζ 2 + phase ξ ζ 6 = 0 := by
  show (ξ 0 + ξ 1 - ξ 2 - ξ 3) - (ζ 1 - ζ 0 - ξ 2 - ξ 3) - (ξ 0 - ξ 3 - ζ 1 + ζ 2) + (ζ 2 - ζ 0 - ξ 1 - ξ 3) = 0
  ring

/-- The same relation on the frequencies. -/
theorem freq_rel : freq 0 - freq 4 - freq 2 + freq 6 = 0 := by
  decide

/-- **The signs `+, −, +, +`** of the four coefficients, at every base point inside. -/
theorem coef_signs {c s : Fin 4 → ℝ} (hc : ∀ k, 0 < c k) (hs : ∀ k, 0 < s k) :
    0 < coef c s 0 ∧ coef c s 4 < 0 ∧ 0 < coef c s 2 ∧ 0 < coef c s 6 := by
  have e0 : coef c s 0 = c 0 * c 1 * c 2 * c 3 := rfl
  have e4 : coef c s 4 = -(s 0 * s 1 * c 2 * c 3) := rfl
  have e2 : coef c s 2 = c 0 * s 1 * s 2 * c 3 := rfl
  have e6 : coef c s 6 = s 0 * c 1 * s 2 * c 3 := rfl
  rw [e0, e4, e2, e6]
  refine ⟨mul_pos (mul_pos (mul_pos (hc 0) (hc 1)) (hc 2)) (hc 3),
    neg_neg_of_pos (mul_pos (mul_pos (mul_pos (hs 0) (hs 1)) (hc 2)) (hc 3)),
    mul_pos (mul_pos (mul_pos (hc 0) (hs 1)) (hs 2)) (hc 3),
    mul_pos (mul_pos (mul_pos (hs 0) (hc 1)) (hs 2)) (hc 3)⟩

/-- With all four sines zero, the cosine of `a − b − c + d` is the product of the four cosines. -/
theorem cos_rel_of_sin {a b c d : ℝ} (ha : Real.sin a = 0) (hb : Real.sin b = 0) (hc : Real.sin c = 0)
    (hd : Real.sin d = 0) : Real.cos (a - b - c + d) = Real.cos a * Real.cos b * Real.cos c * Real.cos d := by
  rw [Real.cos_add, Real.cos_sub, Real.cos_sub, Real.sin_sub, Real.sin_sub, ha, hb, hc, hd]
  ring

/-- **No shift makes four frustrated coefficients positive**: if `k_A k_B k_C k_D < 0` and `a − b − c + d = 0`, the four
numbers `k e^{iφ}` are not all positive reals. -/
theorem no_positive_shift {kA kB kC kD a b c d : ℝ} (hk : kA * kB * kC * kD < 0) (hrel : a - b - c + d = 0) :
    ¬ ((0 < kA * Real.cos a ∧ Real.sin a = 0) ∧ (0 < kB * Real.cos b ∧ Real.sin b = 0) ∧
      (0 < kC * Real.cos c ∧ Real.sin c = 0) ∧ (0 < kD * Real.cos d ∧ Real.sin d = 0)) := by
  rintro ⟨⟨hA, sA⟩, ⟨hB, sB⟩, ⟨hC, sC⟩, ⟨hD, sD⟩⟩
  have h1 := cos_rel_of_sin sA sB sC sD
  rw [hrel, Real.cos_zero] at h1
  have hp : 0 < (kA * Real.cos a) * (kB * Real.cos b) * (kC * Real.cos c) * (kD * Real.cos d) :=
    mul_pos (mul_pos (mul_pos hA hB) hC) hD
  have e : (kA * Real.cos a) * (kB * Real.cos b) * (kC * Real.cos c) * (kD * Real.cos d) =
      (kA * kB * kC * kD) * (Real.cos a * Real.cos b * Real.cos c * Real.cos d) := by ring
  rw [e, ← h1, mul_one] at hp
  linarith

theorem prod_neg {kA kB kC kD : ℝ} (hA : 0 < kA) (hB : kB < 0) (hC : 0 < kC) (hD : 0 < kD) : kA * kB * kC * kD < 0 :=
  mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hA hB) hC) hD

/-- **One plaquette is frustrated by itself.** At every base point inside and for every choice of origins on the fibres, the
conditioned plaquette is not a positive combination of characters: the shifted coefficients `coef T · e^{i·phase a b T}` are
not all positive. -/
theorem no_ferro_shift {c s : Fin 4 → ℝ} (hc : ∀ k, 0 < c k) (hs : ∀ k, 0 < s k) (a b : Fin 4 → ℝ) :
    ¬ ∀ T : Fin 8, 0 < coef c s T * Real.cos (phase a b T) ∧ Real.sin (phase a b T) = 0 := by
  intro h
  obtain ⟨h0, h4, h2, h6⟩ := coef_signs hc hs
  exact no_positive_shift (prod_neg h0 h4 h2 h6) (phase_rel a b) ⟨h 0, h 4, h 2, h 6⟩

/-- **The twisted plaquette is frustrated the same way.** -/
theorem no_ferro_shift_twist {c s : Fin 4 → ℝ} (hc : ∀ k, 0 < c k) (hs : ∀ k, 0 < s k) (a b : Fin 4 → ℝ) :
    ¬ ∀ T : Fin 8, 0 < (-coef c s T) * Real.cos (phase a b T) ∧ Real.sin (phase a b T) = 0 := by
  intro h
  obtain ⟨h0, h4, h2, h6⟩ := coef_signs hc hs
  have hk : (-coef c s 0) * (-coef c s 4) * (-coef c s 2) * (-coef c s 6) < 0 := by
    have := prod_neg h0 h4 h2 h6
    linarith [show (-coef c s 0) * (-coef c s 4) * (-coef c s 2) * (-coef c s 6) =
      coef c s 0 * coef c s 4 * coef c s 2 * coef c s 6 by ring]
  exact no_positive_shift hk (phase_rel a b) ⟨h 0, h 4, h 2, h 6⟩

/-- **No average over the base removes it**: for any positive weights on finitely many base points inside, the averaged
coefficients are frustrated too. -/
theorem avg_no_ferro_shift {ι : Type*} (S : Finset ι) (hS : S.Nonempty) (w : ι → ℝ) (hw : ∀ i ∈ S, 0 < w i)
    (c s : ι → Fin 4 → ℝ) (hc : ∀ i ∈ S, ∀ k, 0 < c i k) (hs : ∀ i ∈ S, ∀ k, 0 < s i k) (a b : Fin 4 → ℝ) :
    ¬ ∀ T : Fin 8, 0 < (∑ i ∈ S, w i * coef (c i) (s i) T) * Real.cos (phase a b T) ∧ Real.sin (phase a b T) = 0 := by
  intro h
  have sg := fun i (hi : i ∈ S) => coef_signs (hc i hi) (hs i hi)
  have h0 : 0 < ∑ i ∈ S, w i * coef (c i) (s i) 0 :=
    Finset.sum_pos (fun i hi => mul_pos (hw i hi) (sg i hi).1) hS
  have h2 : 0 < ∑ i ∈ S, w i * coef (c i) (s i) 2 :=
    Finset.sum_pos (fun i hi => mul_pos (hw i hi) (sg i hi).2.2.1) hS
  have h6 : 0 < ∑ i ∈ S, w i * coef (c i) (s i) 6 :=
    Finset.sum_pos (fun i hi => mul_pos (hw i hi) (sg i hi).2.2.2) hS
  have h4' : 0 < ∑ i ∈ S, -(w i * coef (c i) (s i) 4) :=
    Finset.sum_pos (fun i hi => neg_pos.2 (mul_neg_of_pos_of_neg (hw i hi) (sg i hi).2.1)) hS
  rw [Finset.sum_neg_distrib] at h4'
  have h4 : ∑ i ∈ S, w i * coef (c i) (s i) 4 < 0 := by linarith
  exact no_positive_shift (prod_neg h0 h4 h2 h6) (phase_rel a b) ⟨h 0, h 4, h 2, h 6⟩

end RH.FibreGinibre

end

#print axioms RH.FibreGinibre.tor_mem
#print axioms RH.FibreGinibre.exists_tor
#print axioms RH.FibreGinibre.tor_star
#print axioms RH.FibreGinibre.tor_torus
#print axioms RH.FibreGinibre.haar_bi
#print axioms RH.FibreGinibre.tor_centre
#print axioms RH.FibreGinibre.diag_centre
#print axioms RH.FibreGinibre.off_sq
#print axioms RH.FibreGinibre.re_trace_pair
#print axioms RH.FibreGinibre.phase_eq_freq
#print axioms RH.FibreGinibre.freq_injective
#print axioms RH.FibreGinibre.freq_ne_neg
#print axioms RH.FibreGinibre.re_trace_plaq
#print axioms RH.FibreGinibre.re_trace_plaq_shift
#print axioms RH.FibreGinibre.re_trace_twist
#print axioms RH.FibreGinibre.re_trace_plaq_aligned
#print axioms RH.FibreGinibre.phase_rel
#print axioms RH.FibreGinibre.freq_rel
#print axioms RH.FibreGinibre.coef_signs
#print axioms RH.FibreGinibre.no_positive_shift
#print axioms RH.FibreGinibre.no_ferro_shift
#print axioms RH.FibreGinibre.no_ferro_shift_twist
#print axioms RH.FibreGinibre.avg_no_ferro_shift
