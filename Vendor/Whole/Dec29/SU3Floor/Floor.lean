import Vendor.Whole.Dec25.SpectralWeight.DoublingDefect

/-!
# The floor of the `SU(3)` Wilson weight, and the `SU(3)` lattice gap up to `β = 2/21`

The task of 2026-12-29: go back to the open weak-coupling link and move a proved range with no hypothesis.

The Wilson weight of a plaquette is `e^{−β (1 − Re tr g / N)}`, and `RH.HurwitzGauge.wilson` gives it the floor `e^{−2β}` for
every `N`, from `Re tr g ≥ −N`. That floor is reached only where `−1` is in the group, which needs `N` even. On `SU(3)` the
three eigenvalues are unit complex numbers with product one, and then `Re tr g ≥ −3/2`; the bound is reached exactly at the
two non-trivial centre elements `ωI`, `ω²I`. So the `SU(3)` weight has the floor `e^{−3β/2}`.

* **`re_trace_ge`**: `Re tr g ≥ −3/2` for every `g ∈ SU(3)`. For unit `a, b` and `c = ā b̄`,
  `2 Re (a + b + c) + 3 = |1 + a + b̄|²`.
* **`plaq_centre`**: the centre element `ωI` has `1 − Re tr/3 = 3/2`, so the floor cannot be raised.
* **`wilson3`**: the same weight as `wilson 3`, with the floor `e^{−3β/2}`.
* **`infl_su3`**: so the influence of one plaquette is `tanh (3β/4)` where `RH.SpectralWeight.infl_floor` gave `tanh β`.
* **`smallBox_su3`**, **`uniformGap_su3`**: the criterion `14 τ < 1` of `RH.SpectralWeight.smallBox_of_infl` and
  `uniformGapW_of_infl` now holds for `β ≤ 2/21`, where it held for `β ≤ 1/14`: at `β = 2/21`, `3β/4 = 1/14`, the same number
  `RH.SpectralWeight.floor_fourteenth` checked.

**What moved.** The gap of the four-dimensional `SU(3)` lattice theory, uniform in the volume, from `β ≤ 1/14 = 0.0714` to
`β ≤ 2/21 = 0.0952`, a third more. Nothing else is assumed. Every `SU(N)` with `N` even stays at `1/14`, since there the floor
is reached at `−1`.

**What it is not.** `2/21` is strong coupling. The `SU(3)` crossover of Wilson's theory is near `β = 6`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SU3Floor

open Polynomial Matrix MeasureTheory StatementsV3 RH.SpectralWeight RH.TransferOperator RH.HurwitzGauge

/-! ## Three unit numbers with product one -/

/-- **`Re (a + b + c) ≥ −3/2` for unit complex numbers with `a b c = 1`**: with `c = ā b̄`, `2 Re (a + b + c) + 3 = |1 + a + b̄|²`. -/
theorem re_sum_three {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (habc : a * b * c = 1) : -(3 / 2) ≤ (a + b + c).re := by
  have na : a * (starRingEnd ℂ) a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; norm_num
  have nb : b * (starRingEnd ℂ) b = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hb]; norm_num
  have hc : c = (starRingEnd ℂ) a * (starRingEnd ℂ) b := by
    calc c = c * (a * (starRingEnd ℂ) a) * (b * (starRingEnd ℂ) b) := by rw [na, nb]; ring
      _ = (a * b * c) * (starRingEnd ℂ) a * (starRingEnd ℂ) b := by ring
      _ = _ := by rw [habc, one_mul]
  have ha' : a.re ^ 2 + a.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq a
    rw [ha, Complex.normSq_apply] at h; nlinarith
  have hb' : b.re ^ 2 + b.im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq b
    rw [hb, Complex.normSq_apply] at h; nlinarith
  subst hc
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (1 + a.re + b.re), sq_nonneg (a.im - b.im)]

/-- **An eigenvalue of a unitary matrix has modulus one.** -/
theorem norm_root {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : star A * A = 1) {μ : ℂ}
    (hμ : A.charpoly.IsRoot μ) : ‖μ‖ = 1 := by
  rw [← Matrix.mem_spectrum_iff_isRoot_charpoly, spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hμ
  have hAv : A *ᵥ v = μ • v := by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
    exact hv.symm
  have key : star v ⬝ᵥ v = star (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.star_eq_conjTranspose, hA, Matrix.one_mulVec]
  rw [hAv, star_smul, smul_dotProduct, dotProduct_smul, smul_smul] at key
  have h0 : star v ⬝ᵥ v ≠ 0 := by
    open scoped ComplexOrder in
    intro h; exact hv0 (dotProduct_star_self_eq_zero.1 h)
  have h1 : star μ * μ = 1 := by
    rw [smul_eq_mul] at key
    have h2 : (1 - star μ * μ) * (star v ⬝ᵥ v) = 0 := by rw [sub_mul, one_mul, ← key]; ring
    rcases mul_eq_zero.1 h2 with h | h
    · linear_combination -h
    · exact absurd h h0
  have h3 : Complex.normSq μ = 1 := by
    have := Complex.mul_conj μ
    rw [mul_comm] at this
    have h4 : ((Complex.normSq μ : ℝ) : ℂ) = 1 := by rw [← this]; exact h1
    exact_mod_cast h4
  rw [Complex.normSq_eq_norm_sq] at h3
  nlinarith [norm_nonneg μ]

/-! ## The trace on `SU(3)` -/

/-- **`Re tr g ≥ −3/2` on `SU(3)`.** The characteristic polynomial has three roots, of modulus one (`norm_root`), with sum the trace
and product the determinant `1`. -/
theorem re_trace_ge (g : SUN 3) : -(3 / 2) ≤ (Matrix.trace (g : Matrix (Fin 3) (Fin 3) ℂ)).re := by
  set A := (g : Matrix (Fin 3) (Fin 3) ℂ) with hA
  obtain ⟨hU, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.1 g.2
  have hU' : star A * A = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have hcard : A.charpoly.roots.card = 3 := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨x, y, z, hxyz⟩ := Multiset.card_eq_three.1 hcard
  have hroot : ∀ μ ∈ A.charpoly.roots, ‖μ‖ = 1 := fun μ hμ => norm_root hU' (isRoot_of_mem_roots hμ)
  have hx := hroot x (by rw [hxyz]; simp)
  have hy := hroot y (by rw [hxyz]; simp)
  have htr : A.trace = x + y + z := by rw [Matrix.trace_eq_sum_roots_charpoly, hxyz]; simp; ring
  have hd : x * y * z = 1 := by
    have := Matrix.det_eq_prod_roots_charpoly (A := A)
    rw [hdet, hxyz] at this; simp at this; rw [this]; ring
  rw [htr]
  exact re_sum_three hx hy hd

/-- **A plaquette of `SU(3)` has `1 − Re tr/3 ≤ 3/2`.** -/
theorem plaq_le_three_halves (g : SUN 3) : plaq 3 g ≤ 3 / 2 := by
  have := re_trace_ge g
  unfold plaq
  push_cast
  linarith

/-- The cube root of unity. -/
def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omega_prim : IsPrimitiveRoot omega 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)

theorem omega_re : omega.re = -(1 / 2) := by
  have e : 2 * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [omega, e, Complex.exp_ofReal_mul_I_re]
  have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]

/-- The centre element `ωI` of `SU(3)`. -/
def centre3 : SUN 3 := ⟨omega • 1, by
  have h1 : ‖omega‖ = 1 := omega_prim.norm'_eq_one (by norm_num)
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff, star_smul, star_one, Matrix.smul_mul, Matrix.one_mul, smul_smul,
    Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  refine ⟨?_, omega_prim.pow_eq_one⟩
  have h2 : omega * star omega = 1 := by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
  rw [h2, one_smul]⟩

/-- **The floor is reached at the centre**: `1 − Re tr(ωI)/3 = 3/2`. -/
theorem plaq_centre : plaq 3 centre3 = 3 / 2 := by
  unfold plaq centre3
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  rw [show ((3 : ℕ) : ℂ) = (3 : ℂ) by norm_num, Complex.mul_re]
  simp [omega_re]
  norm_num

/-! ## The weight with its floor -/

/-- **Wilson's `SU(3)` weight with the floor `e^{−3β/2}`.** The weight itself is that of `RH.HurwitzGauge.wilson 3`. -/
def wilson3 {β : ℝ} (hβ : 0 ≤ β) : PlaqWeight 3 :=
  { wilson 3 hβ with
    c := Real.exp (-(3 / 2 * β))
    c_pos := Real.exp_pos _
    lo := fun g => by
      show Real.exp (-(3 / 2 * β)) ≤ Real.exp (-(β * plaq 3 g))
      exact Real.exp_le_exp.2 (by nlinarith [plaq_le_three_halves g]) }

/-- **The influence of one `SU(3)` plaquette is at most `tanh (3β/4)`**, from the floor (`RH.SpectralWeight.infl_floor`). -/
theorem infl_su3 {β : ℝ} (hβ : 0 ≤ β) : Infl (wilson 3 hβ) ((1 - Real.exp (-(3 / 2 * β))) / (1 + Real.exp (-(3 / 2 * β)))) :=
  infl_floor (wilson3 hβ)

/-- `14 tanh (3β/4) < 1` at `β ≤ 2/21`: there `3β/2 ≤ 1/7`, and `e^{−1/7} > 13/15`. -/
theorem floor_su3 {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 2 / 21) :
    14 * ((1 - Real.exp (-(3 / 2 * β))) / (1 + Real.exp (-(3 / 2 * β)))) < 1 := by
  have hpos := Real.exp_pos (-(3 / 2 * β))
  have hE : 13 / 15 < Real.exp (-(3 / 2 * β)) := by
    refine lt_of_lt_of_le ?_ (Real.exp_le_exp.2 (by linarith : -(1 / 7 : ℝ) ≤ -(3 / 2 * β)))
    rw [Real.exp_neg, lt_inv_comm₀ (by norm_num) (Real.exp_pos _)]
    refine lt_of_pow_lt_pow_left₀ 7 (by norm_num) ?_
    rw [← Real.exp_nat_mul, show ((7 : ℕ) : ℝ) * (1 / 7) = 1 by norm_num]
    exact Real.exp_one_lt_d9.trans (by norm_num)
  rw [← mul_div_assoc, div_lt_one (by linarith)]
  linarith

/-! ## The box and the gap -/

/-- **The small box of `SU(3)` for `0 ≤ β ≤ 2/21`.** -/
theorem smallBox_su3 {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 2 / 21) : RH.OneBox.SmallBox 3 β :=
  smallBox_of_infl hβ (infl_su3 hβ) (floor_su3 hβ h)

/-- **The mass gap of the four-dimensional `SU(3)` lattice theory, uniform in the volume, for `0 ≤ β ≤ 2/21`.** -/
theorem uniformGap_su3 {β : ℝ} (hβ : 0 ≤ β) (h : β ≤ 2 / 21) : UniformGap 3 β := by
  rw [← uniformGapW_wilson_iff hβ]
  exact uniformGapW_of_infl _ (infl_su3 hβ) (floor_su3 hβ h)

end RH.SU3Floor

end

#print axioms RH.SU3Floor.re_trace_ge
#print axioms RH.SU3Floor.plaq_centre
#print axioms RH.SU3Floor.smallBox_su3
#print axioms RH.SU3Floor.uniformGap_su3
