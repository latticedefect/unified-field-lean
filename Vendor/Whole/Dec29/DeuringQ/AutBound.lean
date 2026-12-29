import Vendor.Whole.Dec29.DeuringCount.AutBound
import Vendor.Whole.Dec29.DeuringQ.Descent

/-!
# `#Aut(form) ≤ #Aut_F(E)` for the traces prime to `p`

Tom, 2026-12-29: "Prove TowerShape". Plan: `dag/plans/2026-12-29_towershape_deuringq_found.md`.

`RH.DeuringCount.AutBound` over a finite field `F` of characteristic `p ≥ 5`, `q = #F`:

* `curve_j_eq_of_liftAt`: an integer `j` of a lift at the one place is the `j` of the `F`-curve it lifts;
* `curve_a₆_eq_zero_of_jF`, `curve_a₄_eq_zero_of_jF`: `j = 1728` forces `B = 0`, `j = 0` forces `A = 0`;
* **`formAut_le_card_autF`**: for a reduced form of discriminant `t² − 4q` with `p ∤ t`, `formAut ≤ #Aut_F(E)` once
  `(A, 0, A)` forces `j(E) = 1728` and `(A, A, A)` forces `j(E) = 0`. The form `(A, 0, A)` has `t² + 4A² = 4q`, so in `F`
  `t² = −4A²`; `p ∤ t` gives `A ≠ 0` in `F` (if `p ∣ A` then `p ∣ t² = 4q − 4A²`), and `i = t/2A` has `i² = −1`. Over
  `𝔽_p` this step was `A² ≤ p`, which fails at `q` (`q = 125`, `t = 4`, `A = 11`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

noncomputable section

open WeierstrassCurve MulAction IsLocalRing
open RH.DeuringCount (kbar Omega place LiftAt IsReducedForm formAut)

open scoped Classical

namespace RH.DeuringQ

section Units

variable (F : Type) [Field F]

theorem smul_eq_selfF {x : ModelF F} {u : Fˣ} (h4 : (u : F) ^ 4 * x.1.1 = x.1.1)
    (h6 : (u : F) ^ 6 * x.1.2 = x.1.2) : u • x = x :=
  Subtype.ext (by rw [smul_valF, h4, h6])

theorem orderOf_eq_of_valF {u : Fˣ} {n : ℕ} (hn : 0 < n) (h1 : (u : F) ^ n = 1)
    (h2 : ∀ m < n, 0 < m → (u : F) ^ m ≠ 1) : orderOf u = n := by
  rw [orderOf_eq_iff hn]
  refine ⟨Units.ext (by rw [Units.val_pow_eq_pow_val, h1, Units.val_one]), fun m hm hm0 h => h2 m hm hm0 ?_⟩
  rw [← Units.val_pow_eq_pow_val, h, Units.val_one]

end Units

section Curve

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p]

theorem curve_j_mul_ΔF (h5 : 5 ≤ p) (x : ModelF F) :
    @WeierstrassCurve.j _ _ (curveF F x) (isElliptic_curveF p F h5 x) * (-16 * (4 * x.1.1 ^ 3 + 27 * x.1.2 ^ 2)) =
      (-48 * x.1.1) ^ 3 := by
  have := isElliptic_curveF p F h5 x
  have hΔ : (curveF F x).Δ = -16 * (4 * x.1.1 ^ 3 + 27 * x.1.2 ^ 2) := by
    simp only [curveF, RH.TowerCancellation.shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc : (curveF F x).c₄ = -48 * x.1.1 := by
    simp only [curveF, RH.TowerCancellation.shortW, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  rw [← hΔ, ← hc, WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ', mul_comm, ← mul_assoc, Units.mul_inv, one_mul]

/-- **`j = 1728` forces `B = 0`.** -/
theorem curve_a₆_eq_zero_of_jF (h5 : 5 ≤ p) (x : ModelF F)
    (h : @WeierstrassCurve.j _ _ (curveF F x) (isElliptic_curveF p F h5 x) = 1728) : x.1.2 = 0 := by
  have hj := curve_j_mul_ΔF p F h5 x
  rw [h] at hj
  have h2 := two_ne_zero_F p F h5
  have h3 := three_ne_zero_F p F h5
  have : (2 : F) ^ 10 * 3 ^ 6 * x.1.2 ^ 2 = 0 := by linear_combination -hj
  simpa [h2, h3] using this

/-- **`j = 0` forces `A = 0`.** -/
theorem curve_a₄_eq_zero_of_jF (h5 : 5 ≤ p) (x : ModelF F)
    (h : @WeierstrassCurve.j _ _ (curveF F x) (isElliptic_curveF p F h5 x) = 0) : x.1.1 = 0 := by
  have hj := curve_j_mul_ΔF p F h5 x
  rw [h] at hj
  have h2 := two_ne_zero_F p F h5
  have h3 := three_ne_zero_F p F h5
  have : (2 : F) ^ 12 * 3 ^ 3 * x.1.1 ^ 3 = 0 := by linear_combination hj
  simpa [h2, h3] using this

/-- **A unit fixing the model bounds `#Aut` by its order.** -/
theorem orderOf_le_card_autF (h5 : 5 ≤ p) (x : ModelF F) (u : Fˣ) (hu : u • x = x) :
    orderOf u ≤ Nat.card (AutF F x) := by
  rw [← natCard_stabilizer_eq_autF p F h5, ← Nat.card_zpowers]
  exact Subgroup.card_le_of_le (Subgroup.zpowers_le.2 (mem_stabilizer_iff.2 hu))

/-- **`formAut ≤ #Aut_F(E)`** for a reduced form of discriminant `t² − 4q`, `p ∤ t`. -/
theorem formAut_le_card_autF (h5 : 5 ≤ p) {t : ℤ} (hpt : ¬ (p : ℤ) ∣ t) (x : ModelF F) (f : ℤ × ℤ × ℤ)
    (hf : IsReducedForm (4 * (Fintype.card F : ℤ) - t ^ 2) f)
    (hj4 : f.2.1 = 0 ∧ f.1 = f.2.2 → @WeierstrassCurve.j _ _ (curveF F x) (isElliptic_curveF p F h5 x) = 1728)
    (hj6 : f.2.1 = f.1 ∧ f.1 = f.2.2 → @WeierstrassCurve.j _ _ (curveF F x) (isElliptic_curveF p F h5 x) = 0) :
    formAut f ≤ Nat.card (AutF F x) := by
  obtain ⟨A, B, C⟩ := f
  obtain ⟨hA1, -, -, -, -, hdisc⟩ := hf
  simp only at hA1 hdisc hj4 hj6
  have h2 := two_ne_zero_F p F h5
  have h3 := three_ne_zero_F p F h5
  have hq0 : ((Fintype.card F : ℕ) : F) = 0 := FiniteField.cast_card_eq_zero F
  have htF : ((t : ℤ) : F) ≠ 0 := fun h0 => hpt ((CharP.intCast_eq_zero_iff F p t).1 h0)
  unfold formAut
  simp only
  split_ifs with h4 h6
  · -- `τ = i`
    obtain ⟨rfl, rfl⟩ := h4
    have hB := curve_a₆_eq_zero_of_jF p F h5 x (hj4 ⟨rfl, rfl⟩)
    have hcast : ((t : ℤ) : F) ^ 2 = -4 * (A : F) ^ 2 := by
      have : t ^ 2 + 4 * A ^ 2 = 4 * (Fintype.card F : ℤ) := by linarith
      have := congrArg (Int.cast : ℤ → F) this
      push_cast at this
      rw [hq0, mul_zero] at this
      linear_combination this
    have hA0 : (A : F) ≠ 0 := by
      intro h0
      apply htF
      have : ((t : ℤ) : F) ^ 2 = 0 := by rw [hcast, h0]; ring
      exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).1 this
    set i : F := (t : F) * (2 * (A : F))⁻¹ with hi
    have hi2 : i ^ 2 = -1 := by
      rw [hi, mul_pow, hcast, inv_pow]
      field_simp
      ring
    have hi0 : i ≠ 0 := by
      intro h0; rw [h0] at hi2
      have : (1 : F) = 0 := by linear_combination hi2
      exact one_ne_zero this
    have hfix : Units.mk0 i hi0 • x = x := smul_eq_selfF F
      (by rw [Units.val_mk0, show i ^ 4 = (i ^ 2) ^ 2 by ring, hi2]; ring)
      (by rw [hB, mul_zero])
    have hord : orderOf (Units.mk0 i hi0) = 4 := by
      refine orderOf_eq_of_valF F (by norm_num)
        (by rw [Units.val_mk0, show i ^ 4 = (i ^ 2) ^ 2 by ring, hi2]; ring) ?_
      intro m hm hm0
      rw [Units.val_mk0]
      interval_cases m
      · intro h; rw [pow_one] at h; rw [h] at hi2
        exact h2 (by linear_combination hi2)
      · intro h; rw [hi2] at h
        exact h2 (by linear_combination -h)
      · intro h
        have : i = -1 := by linear_combination -h + i * hi2
        rw [this] at hi2
        exact h2 (by linear_combination hi2)
    rw [← hord]
    exact orderOf_le_card_autF p F h5 x _ hfix
  · -- `τ = ρ`
    obtain ⟨rfl, rfl⟩ := h6
    have hA := curve_a₄_eq_zero_of_jF p F h5 x (hj6 ⟨rfl, rfl⟩)
    have hcast : ((t : ℤ) : F) ^ 2 = -3 * (B : F) ^ 2 := by
      have : t ^ 2 + 3 * B ^ 2 = 4 * (Fintype.card F : ℤ) := by linarith
      have := congrArg (Int.cast : ℤ → F) this
      push_cast at this
      rw [hq0, mul_zero] at this
      linear_combination this
    have hB0 : (B : F) ≠ 0 := by
      intro h0
      apply htF
      have : ((t : ℤ) : F) ^ 2 = 0 := by rw [hcast, h0]; ring
      exact (pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).1 this
    set ζ : F := ((t : F) * (B : F)⁻¹ - 1) / 2 with hζdef
    have hζ : ζ ^ 2 + ζ + 1 = 0 := by
      have hr : ((t : F) * (B : F)⁻¹) ^ 2 = -3 := by
        rw [mul_pow, hcast, inv_pow]; field_simp
      have e : (2 : F)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
      rw [hζdef]
      linear_combination (2 : F)⁻¹ ^ 2 * hr +
        (-((t : F) * (B : F)⁻¹ + 1) * (2 : F)⁻¹ - 1) * e
    have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
    have hu0 : -ζ ≠ 0 := by
      intro h0
      have : ζ = 0 := by linear_combination -h0
      rw [this] at hζ
      exact one_ne_zero (by linear_combination hζ)
    have h6' : (-ζ) ^ 6 = 1 := by linear_combination (ζ ^ 3 + 1) * hζ3
    have hfix : Units.mk0 (-ζ) hu0 • x = x :=
      smul_eq_selfF F (by rw [hA, mul_zero]) (by rw [Units.val_mk0, h6', one_mul])
    have hord : orderOf (Units.mk0 (-ζ) hu0) = 6 := by
      refine orderOf_eq_of_valF F (by norm_num) (by rw [Units.val_mk0, h6']) ?_
      intro m hm hm0
      rw [Units.val_mk0]
      interval_cases m
      · intro h
        exact one_ne_zero (by linear_combination hζ + ζ * h : (1 : F) = 0)
      · intro h
        exact h3 (by linear_combination (2 - ζ) * hζ + (ζ - 1) * h : (3 : F) = 0)
      · intro h
        exact h2 (by linear_combination -h - hζ3 : (2 : F) = 0)
      · intro h
        exact h3 (by linear_combination hζ - (ζ + 2) * h + ζ * (ζ + 2) * hζ3 : (3 : F) = 0)
      · intro h
        exact one_ne_zero (by linear_combination -ζ * hζ - (ζ + 1) * h - (ζ + 1) * ζ ^ 2 * hζ3 : (1 : F) = 0)
    rw [← hord]
    exact orderOf_le_card_autF p F h5 x _ hfix
  · -- `u = −1`
    have hu0 : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have hfix : Units.mk0 (-1 : F) hu0 • x = x :=
      smul_eq_selfF F (by rw [Units.val_mk0]; ring) (by rw [Units.val_mk0]; ring)
    have hord : orderOf (Units.mk0 (-1 : F) hu0) = 2 := by
      refine orderOf_eq_of_valF F (by norm_num) (by rw [Units.val_mk0]; ring) ?_
      intro m hm hm0
      rw [Units.val_mk0]
      interval_cases m
      intro h
      exact h2 (by linear_combination -h)
    rw [← hord]
    exact orderOf_le_card_autF p F h5 x _ hfix

end Curve

section Lift

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F p]
  [Algebra F (kbar p)]

/-- **The `j` of a lift at the one place reduces to the `j` of the curve over `F`.** -/
theorem curve_j_eq_of_liftAt (h5 : 5 ≤ p) (x : ModelF F)
    {β₀ : ((curveF F x).baseChange (kbar p)).toAffine.Point →+ ((curveF F x).baseChange (kbar p)).toAffine.Point}
    (L : LiftAt p ((curveF F x).baseChange (kbar p)) β₀) (J : ℤ)
    (hJ : @WeierstrassCurve.j _ _ (L.E'.map (place p).V.subtype) L.isElliptic = J) :
    @WeierstrassCurve.j _ _ (curveF F x) (isElliptic_curveF p F h5 x) = J := by
  have := isElliptic_curveF p F h5 x
  have hU : IsUnit L.E'.Δ := (map_residue_Δ_ne_zero_iff L.E').mp L.hΔ
  have hE' : L.E'.IsElliptic := ⟨hU⟩
  have := L.isElliptic
  have h1 : (L.E'.map (place p).V.subtype).j = (place p).V.subtype L.E'.j := map_j _ _
  have hV : L.E'.j = (J : (place p).V) := by
    apply (place p).V.subtype_injective
    rw [← h1, hJ, map_intCast]
  have h2 : (L.E'.map (residue (place p).V)).j = residue (place p).V L.E'.j := map_j _ _
  have h3 : (L.v • L.E'.map (residue (place p).V)).j = (L.E'.map (residue (place p).V)).j := variableChange_j _ _
  have h4 : (L.v • L.E'.map (residue (place p).V)).j =
      (((curveF F x).baseChange (kbar p)).map (place p).φ.toRingHom).j := by
    simp_rw [L.hv]
  have h6 : (((curveF F x).baseChange (kbar p)).map (place p).φ.toRingHom).j =
      (place p).φ ((curveF F x).baseChange (kbar p)).j := map_j _ _
  have h7 : ((curveF F x).baseChange (kbar p)).j = algebraMap F (kbar p) (curveF F x).j := map_j _ _
  have hk : ((curveF F x).baseChange (kbar p)).j = (J : kbar p) := by
    apply (place p).φ.injective
    rw [← h6, ← h4, h3, h2, hV, map_intCast, map_intCast]
  rw [h7, ← map_intCast (algebraMap F (kbar p))] at hk
  exact (algebraMap F (kbar p)).injective hk

end Lift

end RH.DeuringQ
