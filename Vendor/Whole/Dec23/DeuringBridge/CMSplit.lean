import Vendor.Whole.Dec23.DeuringBridge.HasseForms

/-!
# Deuring's reduction criterion at the split primes: the CM epochs are ordinary there

A curve is ordinary at `p` when it has a nonzero point of order `p` over an algebraically closed field of characteristic `p`.

* `ordinary_of_hasse_ne_zero`: for `W` over `𝔽_p`, `H_p(W) ≠ 0` gives a point of order `p` over every algebraically closed
  `κ` over `𝔽_p` (the converse of `hasse_eq_zero_of_noTorsion`, through `IsAlgClosed.lift`).
* `ordinary_of_map`, `ordinary_of_j_eq`: ordinarity goes along a map `ψ` with `φ ψ = [n]`, `p ∤ n`, and depends only on `j`.
* `schCurve_ordinary` (`j = 1728`, `p ≡ 1 mod 4`) and `fluxE_ordinary` (`j = 0`, `p ≡ 1 mod 3`): from the record's Hasse
  criteria `RH.BilliardBound.schwarzschild_hasse_eq_zero_iff`, `flux_hasse_eq_zero_iff`.
* `cm8_alpha`, `cm8_alpha_sq`: on `y² = x³ + 4x² + 2x` the 2-isogeny with kernel `(0, 0)` and the twist `u² = −2` make a
  rational endomorphism `α`, `α(x, y) = (u⁻²(x + 2/x + 4), u⁻³(y − 2y/x²))`, with `α ∘ α = [−2]` (Mathlib's doubling formula
  and `linear_combination` certificates).
* `cm8_ordinary`: at `p ≡ 1, 3 mod 8` (`p` split in `ℚ(√−2)`), `−2 ≡ a²`, and `β = a + α` has `β² − 2aβ + (a² + 2) = 0`, with
  `p ∣ a² + 2`, `p ∤ 2a` and no integer root, so the Fermat tree's
  `exists_ne_zero_and_char_nsmul_eq_zero_of_comp_self_add_smul_eq_smul_of_dvd_of_not_dvd` gives a point of order `p`.
* `cm16_ordinary` (`j = 287496`, `p ≡ 1 mod 4`) and `cm12_ordinary` (`j = 54000`, `p ≡ 1 mod 3`): along the 2-isogenies to
  `y² = x³ − x` and `y² = x³ + 1`.
* `hasse_cm8_iff`, `hasse_f8000_iff`: at every odd prime `q`, `[x^{q−1}] (x³ + 4x² + 2x)^{(q−1)/2} = 0` exactly when
  `q ≡ 5, 7 mod 8`, both halves of the record's `RH.ClosedPolynomial.hasse_8000`.

Why it is here: it is the split direction of Deuring's criterion for `j = 1728, 0, 8000, 287496, 54000`, which with
`cmEpoch_supersingular` makes the criterion an iff for those epochs.
-/

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve

namespace RH.OggShtuka

/-! ## 1. Ordinary from the Hasse invariant, and along maps -/

/-- **Hasse invariant nonzero gives a point of order `p`**, over every algebraically closed field over `𝔽_p`. -/
theorem ordinary_of_hasse_ne_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) (W : WeierstrassCurve (ZMod p))
    [W.IsElliptic] (hH : W.hasseInvariant p ≠ 0) (κ : Type) [Field κ] [IsAlgClosed κ] [DecidableEq κ]
    [Algebra (ZMod p) κ] :
    ∃ T : (W.map (algebraMap (ZMod p) κ)).toAffine.Point, T ≠ 0 ∧ p • T = 0 := by
  by_contra hno
  apply hH
  refine hasse_eq_zero_of_noTorsion hp2 W fun K _ _ _ _ => ?_
  have : Module.Finite (ZMod p) K := Module.Finite.of_finite
  have : Algebra.IsAlgebraic (ZMod p) K := Algebra.IsAlgebraic.of_finite (ZMod p) K
  let f : K →ₐ[ZMod p] κ := IsAlgClosed.lift
  apply noTorsion_of_ratPointHom (f : K →+* κ) (W.map (algebraMap (ZMod p) K))
  have hW : (W.map (algebraMap (ZMod p) K)).map (f : K →+* κ) = W.map (algebraMap (ZMod p) κ) := by
    rw [WeierstrassCurve.map_map]
    congr 1
    exact f.comp_algebraMap
  rw [hW]
  intro T hT
  by_contra h0
  exact hno ⟨T, h0, hT⟩

/-- **Ordinarity goes along a map** `ψ : W' → W` with `φ ψ = [n]`, `p ∤ n`. -/
theorem ordinary_of_map {κ : Type} [Field κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime] {W W' : WeierstrassCurve κ}
    (ψ : W'.toAffine.Point →+ W.toAffine.Point) (φ : W.toAffine.Point →+ W'.toAffine.Point) (n : ℤ)
    (hn : ¬ (p : ℤ) ∣ n) (hφψ : ∀ Q, φ (ψ Q) = n • Q) (h : ∃ T : W'.toAffine.Point, T ≠ 0 ∧ p • T = 0) :
    ∃ T : W.toAffine.Point, T ≠ 0 ∧ p • T = 0 := by
  obtain ⟨T, hT0, hT⟩ := h
  refine ⟨ψ T, fun h0 => ?_, by rw [← map_nsmul, hT, map_zero]⟩
  have h1 : n • T = 0 := by rw [← hφψ, h0, map_zero]
  apply hn
  rw [← addOrderOf_eq_prime hT hT0]
  exact addOrderOf_dvd_iff_zsmul_eq_zero.2 h1

/-- Ordinarity along an isomorphism of points. -/
theorem ordinary_of_addEquiv {κ : Type} [Field κ] [DecidableEq κ] {p : ℕ} {W W' : WeierstrassCurve κ}
    (e : W'.toAffine.Point ≃+ W.toAffine.Point) (h : ∃ T : W'.toAffine.Point, T ≠ 0 ∧ p • T = 0) :
    ∃ T : W.toAffine.Point, T ≠ 0 ∧ p • T = 0 := by
  obtain ⟨T, hT0, hT⟩ := h
  exact ⟨e T, fun h0 => hT0 (e.injective (h0.trans (map_zero e).symm)), by rw [← map_nsmul, hT, map_zero]⟩

/-- **Ordinarity depends only on `j`** over an algebraically closed field. -/
theorem ordinary_of_j_eq {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ}
    (W W₀ : WeierstrassCurve κ) [W.IsElliptic] [W₀.IsElliptic] (hj : W.j = W₀.j)
    (h : ∃ T : W₀.toAffine.Point, T ≠ 0 ∧ p • T = 0) : ∃ T : W.toAffine.Point, T ≠ 0 ∧ p • T = 0 := by
  obtain ⟨e, -, -⟩ := exists_rational_iso_of_j_eq W W₀ hj
  exact ordinary_of_addEquiv e.symm h

/-! ## 2. `j = 1728` and `j = 0` -/

/-- **`y² = x³ − x` is ordinary at `p ≡ 1 mod 4`.** -/
theorem schCurve_ordinary {p : ℕ} [hp : Fact p.Prime] (hp4 : p % 4 = 1) (κ : Type) [Field κ] [IsAlgClosed κ]
    [DecidableEq κ] [Algebra (ZMod p) κ] : ∃ T : (schCurve κ).toAffine.Point, T ≠ 0 ∧ p • T = 0 := by
  have hp2 : p ≠ 2 := by omega
  have : (RH.FreyStitch.freyAB (1 : ZMod p) 1).IsElliptic := RH.BilliardBound.schwarzschild_isElliptic hp2
  have hH : (RH.FreyStitch.freyAB (1 : ZMod p) 1).hasseInvariant p ≠ 0 := by
    rw [Ne, RH.BilliardBound.schwarzschild_hasse_eq_zero_iff hp2]
    omega
  have hmap : (RH.FreyStitch.freyAB (1 : ZMod p) 1).map (algebraMap (ZMod p) κ) = schCurve κ := by
    ext <;> simp only [RH.FreyStitch.freyAB, schCurve, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_one,
      map_neg, sub_self, mul_one]
  exact ordinary_of_addEquiv (pointAddEquivOfEq hmap) (ordinary_of_hasse_ne_zero hp2 _ hH κ)

/-- **`y² = x³ + 1` is ordinary at `p ≡ 1 mod 3`.** -/
theorem fluxE_ordinary {p : ℕ} [hp : Fact p.Prime] (hp3 : p % 3 = 1) (κ : Type) [Field κ] [IsAlgClosed κ]
    [DecidableEq κ] [Algebra (ZMod p) κ] : ∃ T : (fluxE κ).toAffine.Point, T ≠ 0 ∧ p • T = 0 := by
  have hp5 : 5 ≤ p := by
    have := hp.out.two_le
    have h2 : p ≠ 2 := by omega
    have h4 : p ≠ 4 := by rintro rfl; exact absurd hp.out (by norm_num)
    omega
  have : (RH.BilliardBound.fluxCurve (ZMod p)).IsElliptic := RH.BilliardBound.flux_isElliptic hp5
  have hH : (RH.BilliardBound.fluxCurve (ZMod p)).hasseInvariant p ≠ 0 := by
    rw [Ne, RH.BilliardBound.flux_hasse_eq_zero_iff hp5]
    omega
  have hmap : (RH.BilliardBound.fluxCurve (ZMod p)).map (algebraMap (ZMod p) κ) = fluxE κ := by
    ext <;> simp only [RH.BilliardBound.fluxCurve, fluxE, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_one]
  exact ordinary_of_addEquiv (pointAddEquivOfEq hmap) (ordinary_of_hasse_ne_zero (by omega) _ hH κ)

/-! ## 3. `j = 8000`: the endomorphism `√−2` -/

/-- **The endomorphism `α` of `y² = x³ + 4x² + 2x`**: the 2-isogeny with kernel `(0, 0)` followed by `x ↦ u⁻²(x + 4)`,
`y ↦ u⁻³y`, `u² = −2`. It is rational, kills `(0, y)`, and sends `(x, y)`, `x ≠ 0`, to `(X, Y)` with `2xX = −(x² + 4x + 2)`
and `x²Y = u⁻³ y (x² − 2)`. -/
theorem cm8_alpha {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] (h2 : (2 : κ) ≠ 0) {u : κ}
    (hu : u ^ 2 = -2) [(cm8 κ).IsElliptic] :
    ∃ α : (cm8 κ).toAffine.Point →+ (cm8 κ).toAffine.Point,
      α ∈ WeierstrassCurve.rationalHomSet κ (cm8 κ) (cm8 κ) ∧
      (∀ (y : κ) (h : (cm8 κ).toAffine.Nonsingular 0 y), α (.some 0 y h) = 0) ∧
      ∀ (x y : κ) (h : (cm8 κ).toAffine.Nonsingular x y), x ≠ 0 →
        ∃ (X Y : κ) (h' : (cm8 κ).toAffine.Nonsingular X Y), α (.some x y h) = .some X Y h' ∧
          2 * x * X = -(x ^ 2 + 4 * x + 2) ∧ x ^ 2 * Y = u⁻¹ ^ 3 * y * (x ^ 2 - 2) := by
  have hQ : (cm8 κ).toAffine.Equation 0 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [cm8]
  have hgy : (cm8 κ).veluGy 0 0 = 0 := by simp [WeierstrassCurve.veluGy, cm8]
  have hV : (cm8 κ).veluQuotient2 0 0 = ⟨0, 4, 0, -8, -32⟩ := by
    ext <;> simp [WeierstrassCurve.veluQuotient2, WeierstrassCurve.veluGx, WeierstrassCurve.b₂, cm8] <;> norm_num
  have hΔ : ((cm8 κ).veluQuotient2 0 0).Δ ≠ 0 := by
    rw [hV]
    have : (⟨0, 4, 0, -8, -32⟩ : WeierstrassCurve κ).Δ = 2 ^ 15 := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      norm_num
    rw [this]
    exact pow_ne_zero _ h2
  have : ((cm8 κ).veluQuotient2 0 0).IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]
    exact isUnit_iff_ne_zero.mpr hΔ
  obtain ⟨φ, hφ, hφr, -, -⟩ :=
    WeierstrassCurve.exists_coe_eq_veluPointMap2_and_mem_rationalHomSet_and_comp_eq_two_smul h2 (cm8 κ) hQ hgy hΔ
  have hu0 : u ≠ 0 := by
    intro h0
    rw [h0] at hu
    apply h2
    linear_combination hu
  set C : WeierstrassCurve.VariableChange κ := ⟨Units.mk0 u hu0, -4, 0, 0⟩ with hCdef
  have hC : C • (cm8 κ).veluQuotient2 0 0 = cm8 κ := by
    rw [hV]
    ext
    · rw [WeierstrassCurve.variableChange_a₁]; simp [cm8, hCdef]
    · rw [WeierstrassCurve.variableChange_a₂]
      simp [cm8, hCdef]
      field_simp
      linear_combination (-4) * hu
    · rw [WeierstrassCurve.variableChange_a₃]; simp [cm8, hCdef]
    · rw [WeierstrassCurve.variableChange_a₄]
      simp [cm8, hCdef]
      field_simp
      linear_combination (-2 * (u ^ 2 - 2)) * hu
    · rw [WeierstrassCurve.variableChange_a₆]
      simp [cm8, hCdef]
      norm_num
  obtain ⟨e, he⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange ((cm8 κ).veluQuotient2 0 0) C
  let μ := e.trans (pointAddEquivOfEq hC)
  have hCu : ((C.u⁻¹ : κˣ) : κ) = u⁻¹ := by simp [hCdef]
  have hμP : ∀ (X Y : κ) (h : ((cm8 κ).veluQuotient2 0 0).toAffine.Nonsingular X Y),
      ∃ h' : (cm8 κ).toAffine.Nonsingular (u⁻¹ ^ 2 * X + u⁻¹ ^ 2 * 4) (u⁻¹ ^ 3 * Y + 0 * X + 0),
        μ (.some X Y h) = .some _ _ h' := by
    intro X Y h
    obtain ⟨h₁, e₁⟩ := he X Y h
    have ex : ((C.u⁻¹ : κˣ) : κ) ^ 2 * (X - C.r) = u⁻¹ ^ 2 * X + u⁻¹ ^ 2 * 4 := by
      rw [hCu]; simp only [hCdef]; ring
    have ey : ((C.u⁻¹ : κˣ) : κ) ^ 3 * (Y - C.s * X + (C.s * C.r - C.t)) = u⁻¹ ^ 3 * Y + 0 * X + 0 := by
      rw [hCu]; simp only [hCdef]; ring
    have h' : (cm8 κ).toAffine.Nonsingular (u⁻¹ ^ 2 * X + u⁻¹ ^ 2 * 4) (u⁻¹ ^ 3 * Y + 0 * X + 0) := by
      rw [← ex, ← ey]; exact hC ▸ h₁
    refine ⟨h', ?_⟩
    show pointAddEquivOfEq hC (e _) = _
    rw [e₁, pointAddEquivOfEq_some]
    exact WeierstrassCurve.Affine.Point.some_congr ex ey _ _
  have hμr : μ.toAddMonoidHom ∈ WeierstrassCurve.rationalHomSet κ ((cm8 κ).veluQuotient2 0 0) (cm8 κ) :=
    rational_of_formula _ _ _ (u⁻¹ ^ 2) (u⁻¹ ^ 2 * 4) (u⁻¹ ^ 3) 0 0 hμP
  refine ⟨μ.toAddMonoidHom.comp φ, WeierstrassCurve.comp_mem_rationalHomSet κ (cm8 κ) _ (cm8 κ) hφr hμr,
    fun y h => ?_, fun x y h hx => ?_⟩
  · show μ (φ (.some 0 y h)) = 0
    rw [hφ, WeierstrassCurve.veluPointMap2_some_of_eq h2 hQ hgy hΔ h rfl]
    exact map_zero μ
  · have hv2 : u⁻¹ ^ 2 = -(2 : κ)⁻¹ := by rw [inv_pow, hu, inv_neg]
    obtain ⟨h₂, e₂⟩ := hμP _ _ (WeierstrassCurve.velu2_map_nonsingular h2 h.1 hQ hgy hx hΔ)
    refine ⟨_, _, h₂, ?_, ?_, ?_⟩
    · show μ (φ (.some x y h)) = _
      rw [hφ, WeierstrassCurve.veluPointMap2_some_of_ne h2 hQ hgy hΔ h hx]
      exact e₂
    · simp only [WeierstrassCurve.velu2X, WeierstrassCurve.veluGx, cm8, hv2]
      field_simp
      ring
    · simp only [WeierstrassCurve.velu2Y, WeierstrassCurve.veluGx, cm8]
      field_simp
      ring

/-- **`α ∘ α = [−2]`**: for the endomorphism of `cm8_alpha`, `α(α P) = −2P` for every point. -/
theorem cm8_alpha_sq {κ : Type} [Field κ] [DecidableEq κ] (h2 : (2 : κ) ≠ 0) {u : κ} (hu : u ^ 2 = -2)
    (α : (cm8 κ).toAffine.Point →+ (cm8 κ).toAffine.Point)
    (hα0 : ∀ (y : κ) (h : (cm8 κ).toAffine.Nonsingular 0 y), α (.some 0 y h) = 0)
    (hαP : ∀ (x y : κ) (h : (cm8 κ).toAffine.Nonsingular x y), x ≠ 0 →
        ∃ (X Y : κ) (h' : (cm8 κ).toAffine.Nonsingular X Y), α (.some x y h) = .some X Y h' ∧
          2 * x * X = -(x ^ 2 + 4 * x + 2) ∧ x ^ 2 * Y = u⁻¹ ^ 3 * y * (x ^ 2 - 2)) :
    ∀ P, α (α P) = (-2 : ℤ) • P := by
  have hv : 8 * (u⁻¹ ^ 3) ^ 2 = -1 := by
    rw [← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul, inv_pow, hu]
    field_simp
    norm_num
  set v := u⁻¹ ^ 3 with hvdef
  have hcurve : ∀ {x y : κ}, (cm8 κ).toAffine.Nonsingular x y → y ^ 2 = x ^ 3 + 4 * x ^ 2 + 2 * x := by
    intro x y h
    have := h.1
    rw [WeierstrassCurve.Affine.equation_iff] at this
    simp only [cm8] at this
    linear_combination this
  have htwo : ∀ {x y : κ} (h : (cm8 κ).toAffine.Nonsingular x y), y = 0 →
      (-2 : ℤ) • (Affine.Point.some x y h : (cm8 κ).toAffine.Point) = 0 := by
    intro x y h hy0
    have hyneg : y = (cm8 κ).toAffine.negY x y := by
      simp only [WeierstrassCurve.Affine.negY, cm8, hy0]; ring
    rw [neg_zsmul, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul, two_nsmul,
      WeierstrassCurve.Affine.Point.add_self_of_Y_eq hyneg, neg_zero]
  intro P
  rcases P with _ | ⟨x, y, h⟩
  · show α (α 0) = (-2 : ℤ) • 0
    rw [map_zero, map_zero, zsmul_zero]
  have hy := hcurve h
  by_cases hx : x = 0
  · subst hx
    rw [hα0 y h, map_zero, htwo h (by
      have : y ^ 2 = 0 := by rw [hy]; ring
      exact pow_eq_zero_iff (by norm_num) |>.mp this)]
  obtain ⟨X1, Y1, h₁, e₁, hX1, hY1⟩ := hαP x y h hx
  rw [e₁]
  by_cases hX : X1 = 0
  · have hq : x ^ 2 + 4 * x + 2 = 0 := by rw [hX] at hX1; linear_combination hX1
    have hy0 : y = 0 := by
      have : y ^ 2 = 0 := by rw [hy]; linear_combination x * hq
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    subst hX
    rw [hα0 Y1 h₁, htwo h hy0]
  obtain ⟨X2, Y2, h₂, e₂, hX2, hY2⟩ := hαP X1 Y1 h₁ hX
  rw [e₂]
  have hy0 : y ≠ 0 := by
    intro hy0
    apply hX
    have hq : x * (x ^ 2 + 4 * x + 2) = 0 := by rw [hy0] at hy; linear_combination -hy
    have hq' : x ^ 2 + 4 * x + 2 = 0 := (mul_eq_zero.1 hq).resolve_left hx
    have : 2 * x * X1 = 0 := by rw [hX1, hq', neg_zero]
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero h2 hx)
  have hyneg : y ≠ (cm8 κ).toAffine.negY x y := by
    simp only [WeierstrassCurve.Affine.negY, cm8]
    intro h'
    exact hy0 (cancel_left h2 (by linear_combination h'))
  rw [neg_zsmul, show ((2 : ℤ)) = ((2 : ℕ) : ℤ) from rfl, natCast_zsmul, two_nsmul,
    WeierstrassCurve.Affine.Point.add_self_of_Y_ne hyneg, WeierstrassCurve.Affine.Point.neg_some]
  set l := (cm8 κ).toAffine.slope x x y y with hldef
  have hl : l * (2 * y) = 3 * x ^ 2 + 8 * x + 2 := by
    have h2y : y - (cm8 κ).toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hyneg
    rw [hldef, WeierstrassCurve.Affine.slope_of_Y_ne rfl hyneg, div_mul_eq_mul_div, div_eq_iff h2y]
    simp only [WeierstrassCurve.Affine.negY, cm8]
    ring
  have ha1 : (cm8 κ).toAffine.a₁ = 0 := rfl
  have ha2 : (cm8 κ).toAffine.a₂ = 4 := rfl
  have ha3 : (cm8 κ).toAffine.a₃ = 0 := rfl
  have hMx : (2 : κ) ^ 5 * X1 * y ^ 2 * x ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) hX) (pow_ne_zero _ hy0)) (pow_ne_zero _ hx)
  have hMy : (2 : κ) ^ 9 * X1 ^ 3 * y * x ^ 6 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hX)) hy0) (pow_ne_zero _ hx)
  have hXX : X2 = l ^ 2 - 4 - x - x := by
    have hG : ((2 : κ) ^ 5 * X1 * y ^ 2 * x ^ 2) * (X2 - (l ^ 2 - 4 - x - x)) = 0 := by
      linear_combination (-24*x ^ 4*X1 - 16*x ^ 2*y*X1*l - 64*x ^ 3*X1 - 16*x ^ 2*X1) * hl + (16*x ^ 2*y ^ 2) * hX2 + (-36*x ^ 5 - 192*x ^ 4 + 36*x ^ 2*y ^ 2 - 8*x*y ^ 2*X1 - 304*x ^ 3 + 48*x*y ^ 2 - 128*x ^ 2 + 8*y ^ 2 - 16*x) * hX1 + (-36*x ^ 4 - 192*x ^ 3 - 304*x ^ 2 - 128*x - 16) * hy
    linear_combination cancel_left hMx hG
  have hYY : Y2 = l * (X2 - x) + y := by
    have hG : ((2 : κ) ^ 9 * X1 ^ 3 * y * x ^ 6) * (Y2 - (l * (X2 - x) + y)) = 0 := by
      linear_combination (256*x ^ 7*X1 ^ 3 - 256*x ^ 6*X1 ^ 3*X2) * hl + (-384*x ^ 8*X1 ^ 2 - 1024*x ^ 7*X1 ^ 2 - 256*x ^ 6*X1 ^ 2) * hX2 + (512*x ^ 6*y*X1) * hY2 + (512*x ^ 4*y*v*X1 ^ 3 - 1024*x ^ 4*y*v*X1) * hY1 + (64*x ^ 7*y ^ 2*v ^ 2 - 128*x ^ 6*y ^ 2*v ^ 2*X1 + 256*x ^ 5*y ^ 2*v ^ 2*X1 ^ 2 + 72*x ^ 10 + 512*x ^ 6*y ^ 2*v ^ 2 - 144*x ^ 9*X1 - 512*x ^ 5*y ^ 2*v ^ 2*X1 + 288*x ^ 8*X1 ^ 2 + 192*x ^ 7*X1 ^ 3 + 864*x ^ 9 - 64*x ^ 7*y ^ 2 + 640*x ^ 5*y ^ 2*v ^ 2 - 1152*x ^ 8*X1 + 128*x ^ 6*y ^ 2*X1 + 1152*x ^ 7*X1 ^ 2 - 256*x ^ 5*y ^ 2*X1 ^ 2 - 512*x ^ 3*y ^ 2*v ^ 2*X1 ^ 2 + 512*x ^ 6*X1 ^ 3 + 3808*x ^ 8 - 512*x ^ 6*y ^ 2 - 2720*x ^ 7*X1 + 512*x ^ 5*y ^ 2*X1 + 1024*x ^ 3*y ^ 2*v ^ 2*X1 + 1024*x ^ 6*X1 ^ 2 + 128*x ^ 5*X1 ^ 3 + 7616*x ^ 7 - 1280*x ^ 5*y ^ 2 - 1280*x ^ 3*y ^ 2*v ^ 2 - 2048*x ^ 6*X1 + 256*x ^ 4*y ^ 2*X1 + 512*x ^ 2*y ^ 2*v ^ 2*X1 - 256*x ^ 5*X1 ^ 2 + 6912*x ^ 6 - 1024*x ^ 4*y ^ 2 - 2048*x ^ 2*y ^ 2*v ^ 2 - 192*x ^ 5*X1 - 128*x ^ 4*X1 ^ 2 + 2176*x ^ 5 - 256*x ^ 3*y ^ 2 - 512*x*y ^ 2*v ^ 2 + 512*x ^ 4*X1 - 896*x ^ 4 + 128*x ^ 3*X1 - 768*x ^ 3 - 128*x ^ 2) * hX1 + (-8*x ^ 9*y ^ 2 - 96*x ^ 8*y ^ 2 - 352*x ^ 7*y ^ 2 - 448*x ^ 6*y ^ 2 + 896*x ^ 4*y ^ 2 + 1408*x ^ 3*y ^ 2 + 768*x ^ 2*y ^ 2 + 128*x*y ^ 2) * hv + (72*x ^ 9 + 864*x ^ 8 + 3808*x ^ 7 + 7616*x ^ 6 + 6912*x ^ 5 + 2176*x ^ 4 - 896*x ^ 3 - 768*x ^ 2 - 128*x) * hy
    linear_combination cancel_left hMy hG
  refine WeierstrassCurve.Affine.Point.some_congr ?_ ?_ _ _
  · simp only [WeierstrassCurve.Affine.addX, ha1, ha2]
    linear_combination hXX
  · simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negAddY,
      WeierstrassCurve.Affine.addX, ha1, ha2, ha3]
    linear_combination hYY + l * hXX

/-- **`y² = x³ + 4x² + 2x` is ordinary at `p ≡ 1, 3 mod 8`** (`p` split in `ℚ(√−2)`): over any algebraically closed
field of characteristic `p` it has a nonzero point of order `p`. -/
theorem cm8_ordinary {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
    (hp8 : p % 8 = 1 ∨ p % 8 = 3) : ∃ T : (cm8 κ).toAffine.Point, T ≠ 0 ∧ p • T = 0 := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : κ) ≠ 0 := two_ne_zero_of_charP hp2
  have : (cm8 κ).IsElliptic := cm8_isElliptic hp2
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-2 : κ) two_pos
  obtain ⟨α, hαr, hα0, hαP⟩ := cm8_alpha h2 hu
  have hαα := cm8_alpha_sq h2 hu α hα0 hαP
  obtain ⟨s, hs⟩ : IsSquare (-2 : ZMod p) := (ZMod.exists_sq_eq_neg_two_iff hp2).2 hp8
  set a : ℤ := (s.val : ℤ) with hadef
  have ha : ((a : ℤ) : ZMod p) ^ 2 = -2 := by
    rw [hadef, Int.cast_natCast, ZMod.natCast_zmod_val, sq, hs]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hq : (p : ℤ) ∣ a ^ 2 + 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ha]
    ring
  have ht : ¬ (p : ℤ) ∣ 2 * a := by
    intro h
    rcases hpZ.dvd_or_dvd h with h' | h'
    · exact not_dvd_two_int hp2 h'
    · exact not_dvd_two_int hp2 ((Int.dvd_add_right (dvd_pow h' two_ne_zero)).mp hq)
  let αE : AddMonoid.End ((cm8 κ).baseChange κ).toAffine.Point := α
  have hαE : αE ∈ WeierstrassCurve.rationalEndSubring κ (cm8 κ) :=
    (WeierstrassCurve.mem_rationalEndSubring_iff_mem_rationalHomSet κ (cm8 κ) αE).2 hαr
  have hβE : ((a : AddMonoid.End ((cm8 κ).baseChange κ).toAffine.Point) + αE) ∈
      WeierstrassCurve.rationalEndSubring κ (cm8 κ) :=
    add_mem (intCast_mem _ a) hαE
  have hβr := (WeierstrassCurve.mem_rationalEndSubring_iff_mem_rationalHomSet κ (cm8 κ) _).1 hβE
  let β : (cm8 κ).toAffine.Point →+ (cm8 κ).toAffine.Point :=
    (a : AddMonoid.End ((cm8 κ).baseChange κ).toAffine.Point) + αE
  have hβP : ∀ P, β P = a • P + α P := fun P =>
    congrArg (· + α P) (AddMonoid.End.intCast_apply a P)
  have hchar : β.comp β + (a ^ 2 + 2) • AddMonoidHom.id _ = (2 * a) • β := by
    ext P
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply,
      hβP, map_add, map_zsmul, hαα]
    module
  exact WeierstrassCurve.exists_ne_zero_and_char_nsmul_eq_zero_of_comp_self_add_smul_eq_smul_of_dvd_of_not_dvd p
    (cm8 κ) hβr (2 * a) (a ^ 2 + 2) hchar (fun m hm => by nlinarith [sq_nonneg (m - a)]) hq ht

/-! ## 4. `j = 287496` and `j = 54000` along their 2-isogenies -/

/-- **`y² = x³ − 11x + 14` is ordinary at `p ≡ 1 mod 4`**: the dual of its 2-isogeny to `y² = x³ − 16x ≅ y² = x³ − x`
carries a point of order `p` back. -/
theorem cm16_ordinary {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
    [Algebra (ZMod p) κ] (hp4 : p % 4 = 1) : ∃ T : (cm16 κ).toAffine.Point, T ≠ 0 ∧ p • T = 0 := by
  have hp2 : p ≠ 2 := by omega
  have h2 : (2 : κ) ≠ 0 := two_ne_zero_of_charP hp2
  have : (cm16 κ).IsElliptic := cm16_isElliptic hp2
  have hQ : (cm16 κ).toAffine.Equation 2 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [cm16]
    norm_num
  have hgy : (cm16 κ).veluGy 2 0 = 0 := by simp [WeierstrassCurve.veluGy, cm16]
  have hV : (cm16 κ).veluQuotient2 2 0 = ⟨0, 0, 0, -16, 0⟩ := by
    ext <;> simp [WeierstrassCurve.veluQuotient2, WeierstrassCurve.veluGx, WeierstrassCurve.b₂, cm16] <;> norm_num
  have hΔ : ((cm16 κ).veluQuotient2 2 0).Δ ≠ 0 := by
    rw [hV]
    have : (⟨0, 0, 0, -16, 0⟩ : WeierstrassCurve κ).Δ = 2 ^ 18 := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      norm_num
    rw [this]
    exact pow_ne_zero _ h2
  obtain ⟨φ, -, -, ⟨φ', -, -, hφφ'⟩, -⟩ :=
    WeierstrassCurve.exists_coe_eq_veluPointMap2_and_mem_rationalHomSet_and_comp_eq_two_smul h2 (cm16 κ) hQ hgy hΔ
  set C : WeierstrassCurve.VariableChange κ := ⟨Units.mk0 2 h2, 0, 0, 0⟩ with hCdef
  have hC : C • (cm16 κ).veluQuotient2 2 0 = schCurve κ := by
    rw [hV]
    ext
    · rw [WeierstrassCurve.variableChange_a₁]; simp [schCurve, hCdef]
    · rw [WeierstrassCurve.variableChange_a₂]; simp [schCurve, hCdef]
    · rw [WeierstrassCurve.variableChange_a₃]; simp [schCurve, hCdef]
    · rw [WeierstrassCurve.variableChange_a₄]
      simp [schCurve, hCdef]
      field_simp
      norm_num
    · rw [WeierstrassCurve.variableChange_a₆]; simp [schCurve, hCdef]
  obtain ⟨e, -⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange ((cm16 κ).veluQuotient2 2 0) C
  let μ := e.trans (pointAddEquivOfEq hC)
  let φ'' : ((cm16 κ).veluQuotient2 2 0).toAffine.Point →+ (cm16 κ).toAffine.Point := φ'
  refine ordinary_of_map φ'' φ 2 (not_dvd_two_int hp2) (fun Q => ?_)
    (ordinary_of_addEquiv μ.symm (schCurve_ordinary hp4 κ))
  have h' : φ (φ'' Q) = 2 • Q := DFunLike.congr_fun hφφ' Q
  rw [h', two_nsmul, two_zsmul]

/-- **`y² = x³ − 15x + 22` is ordinary at `p ≡ 1 mod 3`**: the dual of its 2-isogeny to `y² = x³ + 64 ≅ y² = x³ + 1`
carries a point of order `p` back. -/
theorem cm12_ordinary {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
    [Algebra (ZMod p) κ] (hp3 : p % 3 = 1) : ∃ T : (cm12 κ).toAffine.Point, T ≠ 0 ∧ p • T = 0 := by
  have hp2 : p ≠ 2 := by omega
  have hp3' : p ≠ 3 := by omega
  have h2 : (2 : κ) ≠ 0 := two_ne_zero_of_charP hp2
  have h3 : (3 : κ) ≠ 0 := three_ne_zero_of_charP hp3'
  have : (cm12 κ).IsElliptic := cm12_isElliptic hp2 hp3'
  have hQ : (cm12 κ).toAffine.Equation 2 0 := by
    rw [WeierstrassCurve.Affine.equation_iff]
    simp [cm12]
    norm_num
  have hgy : (cm12 κ).veluGy 2 0 = 0 := by simp [WeierstrassCurve.veluGy, cm12]
  have hV : (cm12 κ).veluQuotient2 2 0 = ⟨0, 0, 0, 0, 64⟩ := by
    ext <;> simp [WeierstrassCurve.veluQuotient2, WeierstrassCurve.veluGx, WeierstrassCurve.b₂, cm12] <;> norm_num
  have hΔ : ((cm12 κ).veluQuotient2 2 0).Δ ≠ 0 := by
    rw [hV]
    have : (⟨0, 0, 0, 0, 64⟩ : WeierstrassCurve κ).Δ = -(2 ^ 16 * 3 ^ 3) := by
      simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
      norm_num
    rw [this]
    exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3))
  obtain ⟨φ, -, -, ⟨φ', -, -, hφφ'⟩, -⟩ :=
    WeierstrassCurve.exists_coe_eq_veluPointMap2_and_mem_rationalHomSet_and_comp_eq_two_smul h2 (cm12 κ) hQ hgy hΔ
  set C : WeierstrassCurve.VariableChange κ := ⟨Units.mk0 2 h2, 0, 0, 0⟩ with hCdef
  have hC : C • (cm12 κ).veluQuotient2 2 0 = fluxE κ := by
    rw [hV]
    ext
    · rw [WeierstrassCurve.variableChange_a₁]; simp [fluxE, hCdef]
    · rw [WeierstrassCurve.variableChange_a₂]; simp [fluxE, hCdef]
    · rw [WeierstrassCurve.variableChange_a₃]; simp [fluxE, hCdef]
    · rw [WeierstrassCurve.variableChange_a₄]; simp [fluxE, hCdef]
    · rw [WeierstrassCurve.variableChange_a₆]
      simp [fluxE, hCdef]
      field_simp
      norm_num
  obtain ⟨e, -⟩ := WeierstrassCurve.exists_addEquiv_point_variableChange ((cm12 κ).veluQuotient2 2 0) C
  let μ := e.trans (pointAddEquivOfEq hC)
  let φ'' : ((cm12 κ).veluQuotient2 2 0).toAffine.Point →+ (cm12 κ).toAffine.Point := φ'
  refine ordinary_of_map φ'' φ 2 (not_dvd_two_int hp2) (fun Q => ?_)
    (ordinary_of_addEquiv μ.symm (fluxE_ordinary hp3 κ))
  have h' : φ (φ'' Q) = 2 • Q := DFunLike.congr_fun hφφ' Q
  rw [h', two_nsmul, two_zsmul]

/-! ## 5. Deuring's criterion, both directions -/

/-- **Deuring's criterion for `j = 8000`**: over an algebraically closed field `κ` of odd characteristic `p`, algebraic
over `𝔽_p`, a curve with `j = 8000` has no nonzero point of order `p` exactly when `p ≡ 5, 7 mod 8` (`p` inert in
`ℚ(√−2)`). -/
theorem deuring_criterion_8000 {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime]
    [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] (hp2 : p ≠ 2) (W : WeierstrassCurve κ)
    [W.IsElliptic] (hj : W.j = 8000) :
    (∀ P : W.toAffine.Point, p • P = 0 → P = 0) ↔ p % 8 = 5 ∨ p % 8 = 7 := by
  refine ⟨fun hss => ?_, fun hp8 => cmEpoch_supersingular W (Or.inl ⟨hj, hp8⟩)⟩
  by_contra hs
  have hodd := (hp.out.eq_two_or_odd).resolve_left hp2
  have hp8 : p % 8 = 1 ∨ p % 8 = 3 := by omega
  have : (cm8 κ).IsElliptic := cm8_isElliptic hp2
  obtain ⟨T, hT0, hT⟩ := ordinary_of_j_eq W (cm8 κ) (hj.trans (cm8_j (two_ne_zero_of_charP hp2)).symm)
    (cm8_ordinary hp8)
  exact hT0 (hss T hT)

/-- **Deuring's criterion for `j = 287496`**: a curve with `j = 287496` has no nonzero point of order `p` exactly when
`p ≡ 3 mod 4` (`p` inert in `ℚ(i)`). -/
theorem deuring_criterion_287496 {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime]
    [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] (hp2 : p ≠ 2) (W : WeierstrassCurve κ)
    [W.IsElliptic] (hj : W.j = 287496) :
    (∀ P : W.toAffine.Point, p • P = 0 → P = 0) ↔ p % 4 = 3 := by
  refine ⟨fun hss => ?_, fun hp4 => cmEpoch_supersingular W (Or.inr (Or.inr ⟨hj, hp4⟩))⟩
  by_contra hs
  have hodd := (hp.out.eq_two_or_odd).resolve_left hp2
  have hp4 : p % 4 = 1 := by omega
  have : (cm16 κ).IsElliptic := cm16_isElliptic hp2
  obtain ⟨T, hT0, hT⟩ := ordinary_of_j_eq W (cm16 κ) (hj.trans (cm16_j (two_ne_zero_of_charP hp2)).symm)
    (cm16_ordinary hp4)
  exact hT0 (hss T hT)

/-- **Deuring's criterion for `j = 54000`**: for `p ≥ 5`, a curve with `j = 54000` has no nonzero point of order `p`
exactly when `p ≡ 2 mod 3` (`p` inert in `ℚ(√−3)`). -/
theorem deuring_criterion_54000 {κ : Type} [Field κ] [IsAlgClosed κ] [DecidableEq κ] {p : ℕ} [hp : Fact p.Prime]
    [CharP κ p] [Algebra (ZMod p) κ] [Algebra.IsAlgebraic (ZMod p) κ] (hp5 : 5 ≤ p) (W : WeierstrassCurve κ)
    [W.IsElliptic] (hj : W.j = 54000) :
    (∀ P : W.toAffine.Point, p • P = 0 → P = 0) ↔ p % 3 = 2 := by
  refine ⟨fun hss => ?_, fun hp3 => cmEpoch_supersingular W (Or.inr (Or.inl ⟨hj, hp3, by omega⟩))⟩
  by_contra hs
  have hp3 : p % 3 = 1 := by
    have : p % 3 ≠ 0 := by
      intro h
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp.out).1 (Nat.dvd_of_mod_eq_zero h)
      omega
    omega
  have : (cm12 κ).IsElliptic := cm12_isElliptic (by omega) (by omega)
  obtain ⟨T, hT0, hT⟩ := ordinary_of_j_eq W (cm12 κ)
    (hj.trans (cm12_j (two_ne_zero_of_charP (by omega)) (three_ne_zero_of_charP (by omega))).symm)
    (cm12_ordinary hp3)
  exact hT0 (hss T hT)

/-! ## 6. The record's `hasse_8000`, both halves -/

theorem hasse_cm8_eq (q : ℕ) [Fact q.Prime] :
    (cm8 (ZMod q)).hasseInvariant q =
      4 ^ ((q - 1) / 2) * ((X ^ 3 + 4 * X ^ 2 + 2 * X : (ZMod q)[X]) ^ ((q - 1) / 2)).coeff (q - 1) := by
  have htt : (cm8 (ZMod q)).twoTorsionPolynomial.toPoly = C 4 * (X ^ 3 + 4 * X ^ 2 + 2 * X) := by
    simp [WeierstrassCurve.twoTorsionPolynomial, Cubic.toPoly, cm8, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, map_ofNat]
    ring
  rw [WeierstrassCurve.hasseInvariant, htt, mul_pow, ← C_pow, coeff_C_mul]

/-- **The Hasse invariant of `y² = x³ + 4x² + 2x` vanishes exactly at the primes inert in `ℚ(√−2)`.** -/
theorem hasse_cm8_iff {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) :
    (cm8 (ZMod q)).hasseInvariant q = 0 ↔ q % 8 = 5 ∨ q % 8 = 7 := by
  refine ⟨fun hH => ?_, hasse_cm8⟩
  by_contra hs
  have hodd := (hq.out.eq_two_or_odd).resolve_left hq2
  have hq8 : q % 8 = 1 ∨ q % 8 = 3 := by omega
  have : (cm8 (ZMod q)).IsElliptic := cm8_isElliptic hq2
  classical
  have hss := noTorsion_of_finiteSubfields (cm8 (ZMod q)) (κ := AlgebraicClosure (ZMod q))
    ((hasse_eq_zero_iff_noTorsion hq2 _).1 hH)
  have hmap : (cm8 (ZMod q)).map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))) =
      cm8 (AlgebraicClosure (ZMod q)) := by
    ext <;> simp only [cm8, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_ofNat]
  rw [hmap] at hss
  have : CharP (AlgebraicClosure (ZMod q)) q :=
    charP_of_injective_algebraMap (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))).injective q
  obtain ⟨T, hT0, hT⟩ := cm8_ordinary (κ := AlgebraicClosure (ZMod q)) hq8
  exact hT0 (hss T hT)

/-- **The record's `hasse_8000`, in its polynomial form**: at an odd prime `q`, the coefficient of `x^{q−1}` in
`(x³ + 4x² + 2x)^{(q−1)/2}` is zero mod `q` exactly when `q ≡ 5, 7 mod 8`. -/
theorem hasse_f8000_iff {q : ℕ} [hq : Fact q.Prime] (hq2 : q ≠ 2) :
    ((X ^ 3 + 4 * X ^ 2 + 2 * X : (ZMod q)[X]) ^ ((q - 1) / 2)).coeff (q - 1) = 0 ↔ q % 8 = 5 ∨ q % 8 = 7 := by
  rw [← hasse_cm8_iff hq2, hasse_cm8_eq]
  have h4 : (4 : ZMod q) ^ ((q - 1) / 2) ≠ 0 := pow_ne_zero _ (RH.FreyStitch.four_ne_zero_zmod hq2)
  constructor
  · intro h; rw [h, mul_zero]
  · intro h; exact (mul_eq_zero.1 h).resolve_left h4

end RH.OggShtuka
