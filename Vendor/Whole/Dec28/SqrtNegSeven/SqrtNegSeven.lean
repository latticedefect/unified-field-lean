import Vendor.Whole.Nov07.WeilPositivity.HasseElliptic
import Vendor.Whole.Dec23.DeuringBridge.CMSplit

/-!
# `√−7` on `y² = x³ − 35x − 98`, from its 2-isogeny

`x³ − 35x − 98 = (x − 7)(x² + 7x + 14)`. Let `t² + 7t + 14 = 0` and `u² = 2 + t`.

* `cm7_omega`: Vélu's 2-isogeny with kernel `(t, 0)` lands on `y² = x³ − 35u⁴x − 98u⁶`, which `(x, y) ↦ (u⁻²x, u⁻³y)`
  carries back to the curve. The composite is a rational endomorphism `ω` with
  `x(ω P) = (x + (3t² − 35)/(x − t))/(2 + t)`.
* `cm7_omega_deg`: `ω` has `x`-degree 2 (the degree `d` of the Fermat tree's dual-isogeny file).
* `cm7_omega_charPoly`: `ω² − sω + 2 = 0` with `s = ±1`. The degree form gives an integer `s` (`q_charPoly`,
  `d_eq_zero`); `ω` is not an integer, since 2 is not a square, so `s² < 8`
  (`WeilPos.eq_intCast_or_trace_sq_lt`); and `ω` carries the 2-torsion point `(7, 0)` to `(−7 − t, 0)`, which it fixes,
  so `s` is odd.
* `exists_cm7_omega`: a rational `ω` with `ω² − ω + 2 = 0`, the generator `(1 + √−7)/2` of the maximal order.
* `exists_cm7_sqrt_neg_seven`: `γ = 2ω − 1` has `γ ∘ γ = [−7]`.

These hold over every algebraically closed field in which `2 ≠ 0` and the curve is elliptic (`7 ≠ 0`), of any
characteristic. The 7-isogeny of `RH.OggShtuka.cm7_supersingular` is not used. None of this uses RH.
-/

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve
open P2MW.S_WeierstrassCurve_dualIsogenyExistence_rationalEndSubring.WeierstrassCurve.DualExist
  (d deg_eq XRep d_para d_mul d_one q_charPoly d_eq_zero)

namespace RH.OggShtuka

section Omega

variable {κ : Type} [Field κ] {t u : κ}

/-- `2 + t ≠ 0`: at `t = −2` the polynomial `t² + 7t + 14` is `4`. -/
theorem cm7_two_add_ne (h2 : (2 : κ) ≠ 0) (ht : t ^ 2 + 7 * t + 14 = 0) : (2 : κ) + t ≠ 0 := by
  intro h
  exact pow_ne_zero 2 h2 (by linear_combination ht - (t + 5) * h)

/-- `3t + 11 ≠ 0`: its norm from `ℚ(√−7)` is `16`. -/
theorem cm7_kernel_ne (h2 : (2 : κ) ≠ 0) (ht : t ^ 2 + 7 * t + 14 = 0) : 3 * t + 11 ≠ 0 := by
  intro h
  exact pow_ne_zero 4 h2 (by linear_combination 9 * ht - (3 * t + 10) * h)

theorem cm7_seven_ne_zero [(cm7 κ).IsElliptic] : (7 : κ) ≠ 0 := by
  intro h
  have hΔ : (cm7 κ).Δ ≠ 0 := isUnit_iff_ne_zero.mp ((WeierstrassCurve.isElliptic_iff _).mp inferInstance)
  apply hΔ
  rw [cm7_Δ, h]
  ring

/-- **The endomorphism `ω` of `y² = x³ − 35x − 98`**: the 2-isogeny with kernel `(t, 0)`, `t² + 7t + 14 = 0`, followed by
`x ↦ u⁻²x`, `y ↦ u⁻³y`, `u² = 2 + t`. It is rational and sends `(x, y)`, `x ≠ t`, to `(X, Y)` with
`(2 + t)(x − t)X = x(x − t) − 7(3t + 11)` and `(x − t)²Y = u⁻³y((x − t)² + 7(3t + 11))`. -/
theorem cm7_omega [IsAlgClosed κ] [DecidableEq κ] (h2 : (2 : κ) ≠ 0) (ht : t ^ 2 + 7 * t + 14 = 0)
    (hu : u ^ 2 = 2 + t) [(cm7 κ).IsElliptic] :
    ∃ ω : (cm7 κ).toAffine.Point →+ (cm7 κ).toAffine.Point,
      ω ∈ WeierstrassCurve.rationalHomSet κ (cm7 κ) (cm7 κ) ∧
      ∀ (x y : κ) (h : (cm7 κ).toAffine.Nonsingular x y), x ≠ t →
        ∃ (X Y : κ) (h' : (cm7 κ).toAffine.Nonsingular X Y), ω (.some x y h) = .some X Y h' ∧
          (2 + t) * (x - t) * X = x * (x - t) - 7 * (3 * t + 11) ∧
          (x - t) ^ 2 * Y = u⁻¹ ^ 3 * y * ((x - t) ^ 2 + 7 * (3 * t + 11)) := by
  have hu0 : u ≠ 0 := by
    intro h0
    apply cm7_two_add_ne h2 ht
    rw [← hu, h0]
    ring
  have hQ : (cm7 κ).toAffine.Equation t 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp only [cm7]
    linear_combination -(t - 7) * ht
  have hgy : (cm7 κ).veluGy t 0 = 0 := by simp [WeierstrassCurve.veluGy, cm7]
  have hV : (cm7 κ).veluQuotient2 t 0 = ⟨0, 0, 0, -35 * u ^ 4, -98 * u ^ 6⟩ := by
    ext
    · rfl
    · rfl
    · rfl
    · simp only [WeierstrassCurve.veluQuotient2, WeierstrassCurve.veluGx, cm7]
      linear_combination 35 * (u ^ 2 + 2 + t) * hu + 20 * ht
    · simp only [WeierstrassCurve.veluQuotient2, WeierstrassCurve.veluGx, WeierstrassCurve.b₂, cm7]
      linear_combination 98 * (u ^ 4 + u ^ 2 * (2 + t) + (2 + t) ^ 2) * hu + (77 * t + 49) * ht
  have hΔ0 : (cm7 κ).Δ ≠ 0 := isUnit_iff_ne_zero.mp ((WeierstrassCurve.isElliptic_iff _).mp inferInstance)
  have hΔ : ((cm7 κ).veluQuotient2 t 0).Δ ≠ 0 := by
    rw [hV]
    have : (⟨0, 0, 0, -35 * u ^ 4, -98 * u ^ 6⟩ : WeierstrassCurve κ).Δ = u ^ 12 * (cm7 κ).Δ := by
      simp only [cm7, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      ring
    rw [this]
    exact mul_ne_zero (pow_ne_zero _ hu0) hΔ0
  have : ((cm7 κ).veluQuotient2 t 0).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    exact isUnit_iff_ne_zero.mpr hΔ
  obtain ⟨φ, hφ, hφr, -, -⟩ :=
    WeierstrassCurve.exists_coe_eq_veluPointMap2_and_mem_rationalHomSet_and_comp_eq_two_smul h2 (cm7 κ) hQ hgy hΔ
  set C : WeierstrassCurve.VariableChange κ := ⟨Units.mk0 u hu0, 0, 0, 0⟩ with hCdef
  have hC : C • (cm7 κ).veluQuotient2 t 0 = cm7 κ := by
    rw [hV]
    ext
    · rw [WeierstrassCurve.variableChange_a₁]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₂]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₃]; simp [cm7, hCdef]
    · rw [WeierstrassCurve.variableChange_a₄]
      simp [cm7, hCdef]
      field_simp
    · rw [WeierstrassCurve.variableChange_a₆]
      simp [cm7, hCdef]
      field_simp
  obtain ⟨e, he⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange ((cm7 κ).veluQuotient2 t 0) C
  let μ := e.trans (pointAddEquivOfEq hC)
  have hCu : ((C.u⁻¹ : κˣ) : κ) = u⁻¹ := by simp [hCdef]
  have hμP : ∀ (X Y : κ) (h : ((cm7 κ).veluQuotient2 t 0).toAffine.Nonsingular X Y),
      ∃ h' : (cm7 κ).toAffine.Nonsingular (u⁻¹ ^ 2 * X + 0) (u⁻¹ ^ 3 * Y + 0 * X + 0),
        μ (.some X Y h) = .some _ _ h' := by
    intro X Y h
    obtain ⟨h₁, e₁⟩ := he X Y h
    have ex : ((C.u⁻¹ : κˣ) : κ) ^ 2 * (X - C.r) = u⁻¹ ^ 2 * X + 0 := by
      rw [hCu]; simp only [hCdef]; ring
    have ey : ((C.u⁻¹ : κˣ) : κ) ^ 3 * (Y - C.s * X + (C.s * C.r - C.t)) = u⁻¹ ^ 3 * Y + 0 * X + 0 := by
      rw [hCu]; simp only [hCdef]; ring
    have h' : (cm7 κ).toAffine.Nonsingular (u⁻¹ ^ 2 * X + 0) (u⁻¹ ^ 3 * Y + 0 * X + 0) := by
      rw [← ex, ← ey]; exact hC ▸ h₁
    refine ⟨h', ?_⟩
    show pointAddEquivOfEq hC (e _) = _
    rw [e₁, pointAddEquivOfEq_some]
    exact WeierstrassCurve.Affine.Point.some_congr ex ey _ _
  have hμr : μ.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ ((cm7 κ).veluQuotient2 t 0) (cm7 κ) :=
    rational_of_formula _ _ _ (u⁻¹ ^ 2) 0 (u⁻¹ ^ 3) 0 0 hμP
  refine ⟨μ.toAddMonoidHom.comp φ, WeierstrassCurve.comp_mem_rationalHomSet κ (cm7 κ) _ (cm7 κ) hφr hμr,
    fun x y h hx => ?_⟩
  have hxt : x - t ≠ 0 := sub_ne_zero.mpr hx
  obtain ⟨h₂, e₂⟩ := hμP _ _ (WeierstrassCurve.velu2_map_nonsingular h2 h.1 hQ hgy hx hΔ)
  refine ⟨_, _, h₂, ?_, ?_, ?_⟩
  · show μ (φ (.some x y h)) = _
    rw [hφ, WeierstrassCurve.veluPointMap2_some_of_ne h2 hQ hgy hΔ h hx]
    exact e₂
  · have hv : (2 + t) * u⁻¹ ^ 2 = 1 := by
      rw [← hu, ← mul_pow, mul_inv_cancel₀ hu0, one_pow]
    have hg : (cm7 κ).veluGx t 0 = -(7 * (3 * t + 11)) := by
      simp only [WeierstrassCurve.veluGx, cm7]
      linear_combination 3 * ht
    simp only [WeierstrassCurve.velu2X, hg, add_zero]
    have hd : (x - t) * (x + -(7 * (3 * t + 11)) / (x - t)) = x * (x - t) - 7 * (3 * t + 11) := by
      field_simp
      ring
    linear_combination (x - t) * (x + -(7 * (3 * t + 11)) / (x - t)) * hv + hd
  · have hg : (cm7 κ).veluGx t 0 = -(7 * (3 * t + 11)) := by
      simp only [WeierstrassCurve.veluGx, cm7]
      linear_combination 3 * ht
    have ha1 : (cm7 κ).a₁ = 0 := rfl
    simp only [WeierstrassCurve.velu2Y, hg, ha1, zero_mul, add_zero, zero_add, sub_zero]
    field_simp
    ring

/-- The points of order 2 of the curve: `(a, 0)` has `(a, 0) + (a, 0) = 0`. -/
theorem cm7_two_torsion [DecidableEq κ] {a : κ} (h : (cm7 κ).toAffine.Nonsingular a 0) (m : ℤ) :
    (2 * m) • (Affine.Point.some a 0 h : (cm7 κ).toAffine.Point) = 0 := by
  have hyneg : (0 : κ) = (cm7 κ).toAffine.negY a 0 := by
    simp only [WeierstrassCurve.Affine.negY, cm7]; ring
  rw [mul_comm, mul_zsmul, two_zsmul, WeierstrassCurve.Affine.Point.add_self_of_Y_eq hyneg, zsmul_zero]

end Omega

/-! ## The relation `ω² − sω + 2 = 0`, `s = ±1` -/

/-- A quadratic relation between endomorphisms, read at a point. -/
theorem charPoly_apply {A : Type*} [AddCommGroup A] (ω : AddMonoid.End A) (s n : ℤ)
    (h : ω * ω - (s : AddMonoid.End A) * ω + (n : AddMonoid.End A) = 0) (P : A) :
    ω (ω P) - s • ω P + n • P = 0 := by
  have h1 := DFunLike.congr_fun h P
  change ω (ω P) - (s : AddMonoid.End A) (ω P) + (n : AddMonoid.End A) P = 0 at h1
  rwa [AddMonoid.End.intCast_apply, AddMonoid.End.intCast_apply] at h1

section Relation

variable {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {t : κ}

/-- **`deg ω = 2`** in the Fermat tree's degree form: `x(ω P) = (x² − tx − 7(3t + 11))/((2 + t)(x − t))`, a fraction in
lowest terms. -/
theorem cm7_omega_deg (h2 : (2 : κ) ≠ 0) (ht : t ^ 2 + 7 * t + 14 = 0) [(cm7 κ).IsElliptic]
    (ω : AddMonoid.End ((cm7 κ).baseChange κ).toAffine.Point)
    (hωP : ∀ (x y : κ) (h : (cm7 κ).toAffine.Nonsingular x y), x ≠ t →
      ∃ (X Y : κ) (h' : (cm7 κ).toAffine.Nonsingular X Y),
        (ω : (cm7 κ).toAffine.Point → (cm7 κ).toAffine.Point) (.some x y h) = .some X Y h' ∧
          (2 + t) * (x - t) * X = x * (x - t) - 7 * (3 * t + 11)) :
    d κ (cm7 κ) ω = 2 := by
  have hc : (2 : κ) + t ≠ 0 := cm7_two_add_ne h2 ht
  have hg : (-(7 * (3 * t + 11)) : κ) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero cm7_seven_ne_zero (cm7_kernel_ne h2 ht))
  set g : κ := -(7 * (3 * t + 11)) with hgdef
  have hdu : (X * (X - C t) + C g : κ[X]).natDegree = 2 := by
    have : (X * (X - C t) + C g : κ[X]) = X ^ 2 - C t * X + C g := by ring
    rw [this]
    compute_degree!
  have hdv : (C (2 + t) * (X - C t) : κ[X]).natDegree = 1 := by
    rw [natDegree_C_mul hc, natDegree_X_sub_C]
  have hrep : XRep ((cm7 κ).baseChange κ) ω (X * (X - C t) + C g) (C (2 + t) * (X - C t)) := by
    refine ⟨?_, by rw [hdu, hdv]; norm_num, {t}, Set.finite_singleton t, fun x y h hx => ?_⟩
    · refine ⟨C g⁻¹, -(C g⁻¹ * C (2 + t)⁻¹ * X), ?_⟩
      have e1 : (C g⁻¹ * C g : κ[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hg, C_1]
      have e2 : (C (2 + t)⁻¹ * C (2 + t) : κ[X]) = 1 := by rw [← C_mul, inv_mul_cancel₀ hc, C_1]
      linear_combination e1 - C g⁻¹ * X * (X - C t) * e2
    · obtain ⟨X', Y', h', e', hX'⟩ := hωP x y h (by simpa using hx)
      refine ⟨X', Y', h', e', ?_⟩
      simp only [eval_mul, eval_sub, eval_add, eval_X, eval_C]
      linear_combination hX'
  simp only [d]
  rw [deg_eq hrep, hdu]
  rfl

/-- **`ω² − sω + 2 = 0` with `s = ±1`.** The trace `s` is an integer with `s² < 8` because `ω` is not an integer
(`2 = r²` has no solution), and it is odd because `ω` carries `(7, 0)` to `(−7 − t, 0)`, which it fixes. -/
theorem cm7_omega_charPoly (h2 : (2 : κ) ≠ 0) (ht : t ^ 2 + 7 * t + 14 = 0) [(cm7 κ).IsElliptic]
    (ω : AddMonoid.End ((cm7 κ).baseChange κ).toAffine.Point)
    (hωr : ω ∈ WeierstrassCurve.rationalHomSet κ (cm7 κ) (cm7 κ)) {v : κ}
    (hωP : ∀ (x y : κ) (h : (cm7 κ).toAffine.Nonsingular x y), x ≠ t →
      ∃ (X Y : κ) (h' : (cm7 κ).toAffine.Nonsingular X Y),
        (ω : (cm7 κ).toAffine.Point → (cm7 κ).toAffine.Point) (.some x y h) = .some X Y h' ∧
          (2 + t) * (x - t) * X = x * (x - t) - 7 * (3 * t + 11) ∧
          (x - t) ^ 2 * Y = v * y * ((x - t) ^ 2 + 7 * (3 * t + 11))) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      ω * ω - (s : AddMonoid.End ((cm7 κ).baseChange κ).toAffine.Point) * ω +
        ((2 : ℤ) : AddMonoid.End ((cm7 κ).baseChange κ).toAffine.Point) = 0 := by
  have h7 : (7 : κ) ≠ 0 := cm7_seven_ne_zero
  have hc : (2 : κ) + t ≠ 0 := cm7_two_add_ne h2 ht
  have hdeg : d κ (cm7 κ) ω = 2 := cm7_omega_deg h2 ht ω fun x y h hx => by
    obtain ⟨X, Y, h', e, hX, -⟩ := hωP x y h hx
    exact ⟨X, Y, h', e, hX⟩
  have hωE : ω ∈ rationalEndSubring κ (cm7 κ) :=
    (mem_rationalEndSubring_iff_mem_rationalHomSet κ (cm7 κ) ω).2 hωr
  -- the characteristic polynomial from the degree form
  obtain ⟨s, hrel⟩ : ∃ s : ℤ, ω * ω - (s : AddMonoid.End ((cm7 κ).baseChange κ).toAffine.Point) * ω +
      ((2 : ℤ) : AddMonoid.End ((cm7 κ).baseChange κ).toAffine.Point) = 0 := by
    let S := rationalEndSubring κ (cm7 κ)
    let q : S → ℤ := fun x => d κ (cm7 κ) x.1
    have para : ∀ a b : S, q (a + b) + q (a - b) = 2 * q a + 2 * q b :=
      fun a b => d_para κ (cm7 κ) a.1 b.1 a.2 b.2
    have one : q 1 = 1 := d_one κ (cm7 κ)
    have mul : ∀ a b : S, q (a * b) = q a * q b := fun a b => d_mul κ (cm7 κ) a.1 b.1 a.2 b.2
    have hchar := q_charPoly q para one mul ⟨ω, hωE⟩ 2 (q (1 + ⟨ω, hωE⟩) - 1 - 2) hdeg (by ring)
    have hzero := d_eq_zero κ (cm7 κ) (SetLike.coe_mem _) hchar
    refine ⟨q (1 + ⟨ω, hωE⟩) - 1 - 2, ?_⟩
    generalize q (1 + ⟨ω, hωE⟩) - 1 - 2 = s at hzero ⊢
    push_cast at hzero ⊢
    exact hzero
  refine ⟨s, ?_, hrel⟩
  -- `s² < 8`
  have hlt : s ^ 2 < 8 := by
    rcases WeilPos.eq_intCast_or_trace_sq_lt κ (cm7 κ) hωr with ⟨r, hr⟩ | ⟨-, hlt⟩
    · exfalso
      rw [hr, WeilPos.d_intCast] at hdeg
      have h1 : r < 2 := by nlinarith
      have h3 : -2 < r := by nlinarith
      interval_cases r <;> norm_num at hdeg
    · have := hlt (AddMonoid.End.DualEndData.ofCharPoly ω s 2 hrel)
      simpa using this
  -- the 2-torsion points `(7, 0)` and `(−7 − t, 0)`
  have hns : ∀ {a : κ}, a ^ 3 - 35 * a - 98 = 0 → (cm7 κ).toAffine.Nonsingular a 0 := fun {a} ha =>
    ((cm7 κ).toAffine.equation_iff_nonsingular_of_Δ_ne_zero
      (isUnit_iff_ne_zero.mp ((WeierstrassCurve.isElliptic_iff _).mp inferInstance))).mp (by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp only [cm7]
      linear_combination -ha)
  have hT : (cm7 κ).toAffine.Nonsingular 7 0 := hns (by norm_num)
  have hT' : (cm7 κ).toAffine.Nonsingular (-7 - t) 0 := hns (by linear_combination -(t + 14) * ht)
  have h7t : (7 : κ) ≠ t := by
    intro h
    exact mul_ne_zero (pow_ne_zero 4 h2) h7 (by linear_combination ht + (t + 14) * h)
  have h7t' : (-7 - t : κ) ≠ t := by
    intro h
    exact h7 (by linear_combination 4 * ht + (2 * t + 7) * h)
  set T : (cm7 κ).toAffine.Point := .some 7 0 hT with hTdef
  set T' : (cm7 κ).toAffine.Point := .some (-7 - t) 0 hT' with hT'def
  have hmove : ∀ {a : κ} (h : (cm7 κ).toAffine.Nonsingular a 0), a ≠ t →
      (2 + t) * (a - t) * (-7 - t) = a * (a - t) - 7 * (3 * t + 11) →
      (ω : (cm7 κ).toAffine.Point → (cm7 κ).toAffine.Point) (.some a 0 h) = T' := by
    intro a h ha haX
    obtain ⟨X, Y, h', e, hX, hY⟩ := hωP a 0 h ha
    have hat : a - t ≠ 0 := sub_ne_zero.mpr ha
    rw [e, hT'def]
    refine WeierstrassCurve.Affine.Point.some_congr ?_ ?_ _ _
    · exact mul_left_cancel₀ (mul_ne_zero hc hat) (by rw [hX, haX])
    · exact cancel_left (pow_ne_zero 2 hat) (by rw [hY]; ring)
  have hωT : (ω : (cm7 κ).toAffine.Point → (cm7 κ).toAffine.Point) T = T' :=
    hmove hT h7t (by linear_combination (t - 5) * ht)
  have hωT' : (ω : (cm7 κ).toAffine.Point → (cm7 κ).toAffine.Point) T' = T' :=
    hmove hT' h7t' (by linear_combination (2 * t + 9) * ht)
  -- the relation at `(7, 0)`: `(1 − s) T' = 0`
  have hrelT : T' - s • T' + (2 : ℤ) • T = 0 := by
    let f : (cm7 κ).toAffine.Point → (cm7 κ).toAffine.Point := ω
    have h : f (f T) - s • f T + (2 : ℤ) • T = 0 := charPoly_apply ω s 2 hrel T
    have h1 : f T = T' := hωT
    have h3 : f T' = T' := hωT'
    rw [h1, h3] at h
    exact h
  have hodd : ¬ Even s := by
    rintro ⟨m, hm⟩
    have e1 : (2 : ℤ) • T = 0 := by simpa using cm7_two_torsion hT 1
    have e2 : s • T' = 0 := by rw [hm, ← two_mul]; exact cm7_two_torsion hT' m
    rw [e1, e2, sub_zero, add_zero] at hrelT
    exact WeierstrassCurve.Affine.Point.some_ne_zero hT' hrelT
  have h1 : s < 3 := by nlinarith
  have h3 : -3 < s := by nlinarith
  interval_cases s <;> simp_all

end Relation

/-! ## `(1 + √−7)/2` and `√−7` -/

/-- **The CM of `y² = x³ − 35x − 98` by the maximal order of `ℚ(√−7)`**: over every algebraically closed field with
`2 ≠ 0` in which the curve is elliptic there is a rational endomorphism `ω` with `ω² + 2 = ω`. -/
theorem exists_cm7_omega {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] (h2 : (2 : κ) ≠ 0)
    [(cm7 κ).IsElliptic] :
    ∃ ω : (cm7 κ).toAffine.Point →+ (cm7 κ).toAffine.Point,
      ω ∈ WeierstrassCurve.rationalHomSet κ (cm7 κ) (cm7 κ) ∧ ∀ P, ω (ω P) + (2 : ℤ) • P = ω P := by
  obtain ⟨t, ht⟩ : ∃ t : κ, t ^ 2 + 7 * t + 14 = 0 := by
    have hdeg : (X ^ 2 + 7 * X + 14 : κ[X]).natDegree = 2 := by compute_degree!
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root (X ^ 2 + 7 * X + 14 : κ[X])
      (ne_of_gt (natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; norm_num)))
    exact ⟨t, by simpa using ht⟩
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 + t) two_pos
  obtain ⟨ω, hωr, hωP⟩ := cm7_omega h2 ht hu
  let ωE : AddMonoid.End ((cm7 κ).baseChange κ).toAffine.Point := ω
  obtain ⟨s, hs, hrel⟩ := cm7_omega_charPoly h2 ht ωE hωr hωP
  have hrelP : ∀ P : (cm7 κ).toAffine.Point, ω (ω P) - s • ω P + (2 : ℤ) • P = 0 :=
    fun P => charPoly_apply ωE s 2 hrel P
  rcases hs with rfl | rfl
  · refine ⟨ω, hωr, fun P => ?_⟩
    have h := hrelP P
    rw [one_smul] at h
    rw [← sub_eq_zero, ← h]
    abel
  · have hnE : -ωE ∈ WeierstrassCurve.rationalEndSubring κ (cm7 κ) :=
      neg_mem ((WeierstrassCurve.mem_rationalEndSubring_iff_mem_rationalHomSet κ (cm7 κ) ωE).2 hωr)
    refine ⟨-ω, (WeierstrassCurve.mem_rationalEndSubring_iff_mem_rationalHomSet κ (cm7 κ) _).1 hnE, fun P => ?_⟩
    have h := hrelP P
    rw [neg_one_smul] at h
    rw [AddMonoidHom.neg_apply, AddMonoidHom.neg_apply, map_neg, neg_neg, ← sub_eq_zero, ← h]
    abel

/-- **`√−7` on `y² = x³ − 35x − 98`**: `γ = 2ω − 1` is a rational endomorphism with `γ ∘ γ = [−7]`. -/
theorem exists_cm7_sqrt_neg_seven {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] (h2 : (2 : κ) ≠ 0)
    [(cm7 κ).IsElliptic] :
    ∃ γ : (cm7 κ).toAffine.Point →+ (cm7 κ).toAffine.Point,
      γ ∈ WeierstrassCurve.rationalHomSet κ (cm7 κ) (cm7 κ) ∧
        γ.comp γ = (-7 : ℤ) • AddMonoidHom.id _ := by
  obtain ⟨ω, hωr, hω⟩ := exists_cm7_omega (κ := κ) h2
  let ωE : AddMonoid.End ((cm7 κ).baseChange κ).toAffine.Point := ω
  have hωE : ωE ∈ WeierstrassCurve.rationalEndSubring κ (cm7 κ) :=
    (WeierstrassCurve.mem_rationalEndSubring_iff_mem_rationalHomSet κ (cm7 κ) ωE).2 hωr
  have hγE : ωE + ωE - 1 ∈ WeierstrassCurve.rationalEndSubring κ (cm7 κ) :=
    sub_mem (add_mem hωE hωE) (one_mem _)
  let γ : (cm7 κ).toAffine.Point →+ (cm7 κ).toAffine.Point := ω + ω - AddMonoidHom.id _
  refine ⟨γ, (WeierstrassCurve.mem_rationalEndSubring_iff_mem_rationalHomSet κ (cm7 κ) _).1 hγE, ?_⟩
  ext P
  have hγP : ∀ Q, γ Q = ω Q + ω Q - Q := fun Q => rfl
  have h : ω (ω P) = ω P - (2 : ℤ) • P := eq_sub_of_add_eq (hω P)
  rw [AddMonoidHom.comp_apply, hγP, hγP, map_sub, map_add, h, AddMonoidHom.smul_apply, AddMonoidHom.id_apply]
  module

end RH.OggShtuka

#print axioms RH.OggShtuka.cm7_omega
#print axioms RH.OggShtuka.cm7_omega_deg
#print axioms RH.OggShtuka.cm7_omega_charPoly
#print axioms RH.OggShtuka.exists_cm7_omega
#print axioms RH.OggShtuka.exists_cm7_sqrt_neg_seven
