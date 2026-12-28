import Vendor.Whole.Dec27.CMTorus.Stabilizers
import Vendor.FLT.Theorems.Thm_PeriodPair_lattice_eq_of_g2_eq_of_g3_eq

/-!
# `j` is a complete invariant, and Turok's universes are the CM curves

Tom, 2026-12-27: "prove as much as you can". `CornerJoins` showed that Turok's `x = 0` and `x = 3` universes have the `j`
of `E_i` and `E_ρ`. Here the curves themselves are identified, and `j` classifies lattices up to scaling.

**The curve.** **`j_weierstrassCurve`**: Mathlib's `j` of the Weierstrass curve of a lattice is the lattice `j`
(`PeriodPair.jLattice_eq_c₄_pow_three_div_Δ`). **`iso_of_j_eq`**: any elliptic curve over `ℂ` with the `j` of a lattice is a
change of variables of that lattice's curve (Mathlib's `WeierstrassCurve.exists_variableChange_of_j_eq`).
**`turok_three_iso`**, **`turok_zero_iso`**, `turok_nine_halves_iso`: the Legendre curve of every Turok universe with
`x = 3` is isomorphic to the curve of `ℤρ + ℤ`, and with `x = 0` or `x = 9/2` to the curve of `ℤi + ℤ`
(`RH.CMCorners.legendreCurve_j`, `jLegendre_eq_jTurok`).

**The lattice.** `mem_lattice_scale`, **`G_scale`**: `G_n(αL) = α^{−n} G_n(L)`; `g₂_scale`, `g₃_scale`,
**`jLattice_scale`**: `j(αL) = j(L)`; `G_congr`: `G_n` depends only on the lattice. **`exists_unit_of_j_eq`**: equal `j`
give `β ≠ 0` with `β⁴g₂' = g₂`, `β⁶g₃' = g₃` (three cases: `g₂ = 0`, `g₃ = 0`, neither). **`jLattice_eq_iff`**: two
lattices have the same `j` exactly when one is a scaling of the other (with the FLT body's
`PeriodPair.lattice_eq_of_g2_eq_of_g3_eq`). **`jLattice_eq_zero_iff`**, **`jLattice_eq_1728_iff`**: `j = 0` exactly on
the scalings of `ℤρ + ℤ`, `j = 1728` exactly on the scalings of `ℤi + ℤ`.

**Triviality check.** The scaling laws are a reindexing of the Eisenstein sums; the case analysis is algebra. The content
is the two joins: Turok's Legendre curves are the CM curves (through Mathlib's classification of curves by `j` over a
separably closed field), and the lattice `j` of the FLT body is a complete invariant of lattices up to scaling.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CMTorus.HodgeLocus

attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. The curve of a lattice -/

/-- The Weierstrass curve of a lattice is elliptic. -/
theorem isElliptic_lattice (L : PeriodPair) : L.weierstrassCurve.IsElliptic :=
  ⟨(PeriodPair.DiscriminantNeZero.weierstrassCurve_Δ_ne_zero (PeriodPair.discriminant_ne_zero L)).isUnit⟩

/-- **Mathlib's `j` of the curve of a lattice is the lattice `j`.** -/
theorem j_weierstrassCurve (L : PeriodPair) :
    @WeierstrassCurve.j ℂ _ L.weierstrassCurve (isElliptic_lattice L) = L.jLattice := by
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    PeriodPair.jLattice_eq_c₄_pow_three_div_Δ]
  ring

/-- **An elliptic curve with the `j` of a lattice is a change of variables of the lattice's curve.** -/
theorem iso_of_j_eq {E : WeierstrassCurve ℂ} [E.IsElliptic] (L : PeriodPair) (h : E.j = L.jLattice) :
    ∃ C : WeierstrassCurve.VariableChange ℂ, C • E = L.weierstrassCurve := by
  have := isElliptic_lattice L
  exact WeierstrassCurve.exists_variableChange_of_j_eq E L.weierstrassCurve (h.trans (j_weierstrassCurve L).symm)

/-- **Turok's `x = 3` universes are `E_ρ`**: for `m ≠ 0, 1` with `x = (1 + m)²/m = 3`, the Legendre curve
`y² = x(x − 1)(x − m)` is isomorphic over `ℂ` to the curve of `ℤρ + ℤ`. -/
theorem turok_three_iso {m : ℂ} (hm0 : m ≠ 0) (hm1 : m ≠ 1) (h : RH.CMCorners.turokX m = 3) :
    ∃ C : WeierstrassCurve.VariableChange ℂ,
      C • RH.CMCorners.legendreCurve m = (PeriodPair.ofTau RH.EisensteinTorus.rho).weierstrassCurve := by
  have := RH.CMCorners.legendreCurve_isElliptic (K := ℂ) two_ne_zero hm0 hm1
  apply iso_of_j_eq
  rw [RH.CMCorners.legendreCurve_j, RH.CMCorners.jLegendre_eq_jTurok hm0 hm1, h, jLattice_rho]
  norm_num [RH.CMCorners.jTurok]

/-- **Turok's `x = 0` universe is `E_i`**: the Legendre curve at `x = 0` (`m = −1`) is isomorphic to the curve of
`ℤi + ℤ`. -/
theorem turok_zero_iso {m : ℂ} (hm0 : m ≠ 0) (hm1 : m ≠ 1) (h : RH.CMCorners.turokX m = 0) :
    ∃ C : WeierstrassCurve.VariableChange ℂ,
      C • RH.CMCorners.legendreCurve m = (PeriodPair.ofTau UpperHalfPlane.I).weierstrassCurve := by
  have := RH.CMCorners.legendreCurve_isElliptic (K := ℂ) two_ne_zero hm0 hm1
  apply iso_of_j_eq
  rw [RH.CMCorners.legendreCurve_j, RH.CMCorners.jLegendre_eq_jTurok hm0 hm1, h, jLattice_I]
  norm_num [RH.CMCorners.jTurok]

/-- **Turok's `x = 9/2` universes (`m = 2, ½`) are `E_i` too.** -/
theorem turok_nine_halves_iso {m : ℂ} (hm0 : m ≠ 0) (hm1 : m ≠ 1) (h : RH.CMCorners.turokX m = 9 / 2) :
    ∃ C : WeierstrassCurve.VariableChange ℂ,
      C • RH.CMCorners.legendreCurve m = (PeriodPair.ofTau UpperHalfPlane.I).weierstrassCurve := by
  have := RH.CMCorners.legendreCurve_isElliptic (K := ℂ) two_ne_zero hm0 hm1
  apply iso_of_j_eq
  rw [RH.CMCorners.legendreCurve_j, RH.CMCorners.jLegendre_eq_jTurok hm0 hm1, h, jLattice_I]
  norm_num [RH.CMCorners.jTurok]

/-! ## 2. Scaling a lattice -/

theorem mem_lattice_scale (L : PeriodPair) (α : ℂˣ) (w : ℂ) :
    w ∈ (L.scale α).lattice ↔ ∃ l ∈ L.lattice, w = α * l := by
  unfold PeriodPair.lattice
  simp only [Submodule.mem_span_pair, PeriodPair.scale_ω₁, PeriodPair.scale_ω₂]
  constructor
  · rintro ⟨c, d, h⟩
    refine ⟨c • L.ω₁ + d • L.ω₂, ⟨c, d, rfl⟩, ?_⟩
    rw [← h]
    simp only [zsmul_eq_mul]
    ring
  · rintro ⟨l, ⟨c, d, rfl⟩, rfl⟩
    exact ⟨c, d, by simp only [zsmul_eq_mul]; ring⟩

/-- **`G_n(αL) = α^{−n} G_n(L)`.** -/
theorem G_scale (L : PeriodPair) (α : ℂˣ) (n : ℕ) : (L.scale α).G n = ((α : ℂ) ^ n)⁻¹ * L.G n := by
  let e : L.lattice ≃ (L.scale α).lattice :=
    { toFun := fun l => ⟨α * l, (mem_lattice_scale L α _).2 ⟨l, l.2, rfl⟩⟩
      invFun := fun l => ⟨(α⁻¹ : ℂˣ) * l, by
        obtain ⟨l0, hl0, h⟩ := (mem_lattice_scale L α l).1 l.2
        rw [h, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        exact hl0⟩
      left_inv := fun l => by
        ext
        show ((α⁻¹ : ℂˣ) : ℂ) * ((α : ℂ) * l) = l
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun l => by
        ext
        show (α : ℂ) * (((α⁻¹ : ℂˣ) : ℂ) * l) = l
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
  unfold PeriodPair.G
  rw [← e.tsum_eq, ← tsum_mul_left]
  congr 1
  ext l
  show (((α : ℂ) * l) ^ n)⁻¹ = ((α : ℂ) ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹
  rw [mul_pow, mul_inv]

theorem g₂_scale (L : PeriodPair) (α : ℂˣ) : (L.scale α).g₂ = ((α : ℂ) ^ 4)⁻¹ * L.g₂ := by
  rw [PeriodPair.g₂, PeriodPair.g₂, G_scale]; ring

theorem g₃_scale (L : PeriodPair) (α : ℂˣ) : (L.scale α).g₃ = ((α : ℂ) ^ 6)⁻¹ * L.g₃ := by
  rw [PeriodPair.g₃, PeriodPair.g₃, G_scale]; ring

/-- `G_n` depends only on the lattice. -/
theorem G_congr {L L' : PeriodPair} (h : L.lattice = L'.lattice) (n : ℕ) : L.G n = L'.G n := by
  unfold PeriodPair.G
  rw [h]

theorem jLattice_congr {L L' : PeriodPair} (h : L.lattice = L'.lattice) : L.jLattice = L'.jLattice := by
  unfold PeriodPair.jLattice PeriodPair.g₂ PeriodPair.g₃
  rw [G_congr h, G_congr h]

/-- **`j` is invariant under scaling.** -/
theorem jLattice_scale (L : PeriodPair) (α : ℂˣ) : (L.scale α).jLattice = L.jLattice := by
  have hα : (α : ℂ) ≠ 0 := α.ne_zero
  unfold PeriodPair.jLattice
  rw [g₂_scale, g₃_scale]
  rw [show 1728 * (((α : ℂ) ^ 4)⁻¹ * L.g₂) ^ 3 = ((α : ℂ) ^ 12)⁻¹ * (1728 * L.g₂ ^ 3) by ring,
    show (((α : ℂ) ^ 4)⁻¹ * L.g₂) ^ 3 - 27 * (((α : ℂ) ^ 6)⁻¹ * L.g₃) ^ 2 =
      ((α : ℂ) ^ 12)⁻¹ * (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) by ring,
    mul_div_mul_left _ _ (inv_ne_zero (pow_ne_zero 12 hα))]

/-! ## 3. `j` is a complete invariant -/

/-- **Equal `j` give the scaling**: `β ≠ 0` with `β⁴g₂' = g₂` and `β⁶g₃' = g₃`. -/
theorem exists_unit_of_j_eq {g₂ g₃ g₂' g₃' : ℂ} (hD : g₂ ^ 3 - 27 * g₃ ^ 2 ≠ 0) (hD' : g₂' ^ 3 - 27 * g₃' ^ 2 ≠ 0)
    (hj : 1728 * g₂ ^ 3 / (g₂ ^ 3 - 27 * g₃ ^ 2) = 1728 * g₂' ^ 3 / (g₂' ^ 3 - 27 * g₃' ^ 2)) :
    ∃ β : ℂ, β ≠ 0 ∧ β ^ 4 * g₂' = g₂ ∧ β ^ 6 * g₃' = g₃ := by
  rw [div_eq_div_iff hD hD'] at hj
  have K : g₂ ^ 3 * g₃' ^ 2 = g₂' ^ 3 * g₃ ^ 2 := by linear_combination (-1 / 46656 : ℂ) * hj
  by_cases h2 : g₂ = 0
  · subst h2
    have h3 : g₃ ≠ 0 := by rintro rfl; simp at hD
    have h2' : g₂' = 0 := by
      have : g₂' ^ 3 * g₃ ^ 2 = 0 := by rw [← K]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact pow_eq_zero_iff (by norm_num) |>.1 h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) h3
    subst h2'
    have h3' : g₃' ≠ 0 := by rintro rfl; simp at hD'
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (g₃ / g₃') (by norm_num : 0 < 6)
    refine ⟨β, fun h0 => ?_, by ring, ?_⟩
    · rw [h0, zero_pow (by norm_num)] at hβ
      exact h3 ((div_eq_zero_iff.1 hβ.symm).resolve_right h3')
    · rw [hβ]; field_simp
  by_cases h3 : g₃ = 0
  · subst h3
    have h3' : g₃' = 0 := by
      have : g₂ ^ 3 * g₃' ^ 2 = 0 := by rw [K]; ring
      rcases mul_eq_zero.1 this with h | h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.1 h) h2
      · exact pow_eq_zero_iff (by norm_num) |>.1 h
    subst h3'
    have h2' : g₂' ≠ 0 := by rintro rfl; simp at hD'
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (g₂ / g₂') (by norm_num : 0 < 4)
    refine ⟨β, fun h0 => ?_, ?_, by ring⟩
    · rw [h0, zero_pow (by norm_num)] at hβ
      exact h2 ((div_eq_zero_iff.1 hβ.symm).resolve_right h2')
    · rw [hβ]; field_simp
  have h2' : g₂' ≠ 0 := by
    rintro rfl
    have : g₂ ^ 3 * g₃' ^ 2 = 0 := by rw [K]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact h2 (pow_eq_zero_iff (by norm_num) |>.1 h)
    · have : g₃' = 0 := pow_eq_zero_iff (by norm_num) |>.1 h
      subst this; simp at hD'
  have h3' : g₃' ≠ 0 := by
    rintro rfl
    have : g₂' ^ 3 * g₃ ^ 2 = 0 := by rw [← K]; ring
    rcases mul_eq_zero.1 this with h | h
    · exact h2' (pow_eq_zero_iff (by norm_num) |>.1 h)
    · exact h3 (pow_eq_zero_iff (by norm_num) |>.1 h)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (g₃ * g₂' / (g₃' * g₂)) (by norm_num : 0 < 2)
  have hγ : g₃ * g₂' / (g₃' * g₂) ≠ 0 := div_ne_zero (mul_ne_zero h3 h2') (mul_ne_zero h3' h2)
  refine ⟨β, fun h0 => ?_, ?_, ?_⟩
  · rw [h0, zero_pow (by norm_num)] at hβ
    exact hγ hβ.symm
  · rw [show β ^ 4 = (β ^ 2) ^ 2 by ring, hβ, div_pow, div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero 2 (mul_ne_zero h3' h2))]
    linear_combination (-1 : ℂ) * K
  · rw [show β ^ 6 = (β ^ 2) ^ 3 by ring, hβ, div_pow, div_mul_eq_mul_div,
      div_eq_iff (pow_ne_zero 3 (mul_ne_zero h3' h2))]
    linear_combination (-(g₃ * g₃')) * K

/-- **`j` is a complete invariant of lattices up to scaling**: `j(L) = j(L')` exactly when `L' = αL` for some `α ≠ 0`
(with the FLT body's `PeriodPair.lattice_eq_of_g2_eq_of_g3_eq`). -/
theorem jLattice_eq_iff (L L' : PeriodPair) :
    L.jLattice = L'.jLattice ↔ ∃ α : ℂˣ, (L.scale α).lattice = L'.lattice := by
  constructor
  · intro hj
    have hD := PeriodPair.discriminant_ne_zero L
    have hD' := PeriodPair.discriminant_ne_zero L'
    unfold PeriodPair.DiscriminantNeZero at hD hD'
    unfold PeriodPair.jLattice at hj
    obtain ⟨β, hβ0, h4, h6⟩ := exists_unit_of_j_eq hD hD' hj
    refine ⟨Units.mk0 β hβ0, PeriodPair.lattice_eq_of_g2_eq_of_g3_eq _ _ ?_ ?_⟩
    · rw [g₂_scale, Units.val_mk0, ← h4]
      field_simp
    · rw [g₃_scale, Units.val_mk0, ← h6]
      field_simp
  · rintro ⟨α, h⟩
    rw [← jLattice_scale L α]
    exact jLattice_congr h

/-- **`j = 0` exactly on the scalings of `ℤρ + ℤ`.** -/
theorem jLattice_eq_zero_iff (L : PeriodPair) :
    L.jLattice = 0 ↔ ∃ α : ℂˣ, ((PeriodPair.ofTau RH.EisensteinTorus.rho).scale α).lattice = L.lattice := by
  rw [← jLattice_eq_iff, jLattice_rho, eq_comm]

/-- **`j = 1728` exactly on the scalings of `ℤi + ℤ`.** -/
theorem jLattice_eq_1728_iff (L : PeriodPair) :
    L.jLattice = 1728 ↔ ∃ α : ℂˣ, ((PeriodPair.ofTau UpperHalfPlane.I).scale α).lattice = L.lattice := by
  rw [← jLattice_eq_iff, jLattice_I, eq_comm]

end RH.CMTorus.HodgeLocus
