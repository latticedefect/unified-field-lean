import Vendor.Whole.Dec29.DeuringCount.Homothety

/-!
# `#Aut(form) ≤ #Aut_{𝔽_p}(E)`

Tom, 2026-12-29: "close Deuring's count".

* `LiftAt.curve_j_eq`: an integer `j` of a lift at the one place is the `j` of the `𝔽_p`-curve it lifts (reduction,
  `v • Ē' = E_k^φ`, base change);
* `curve_a₆_eq_zero_of_j`, `curve_a₄_eq_zero_of_j`: on `y² = x³ + Ax + B` over `𝔽_p`, `p ≥ 5`, `j = 1728` forces `B = 0`
  and `j = 0` forces `A = 0`;
* `orderOf_le_card_aut`: a unit `u` with `u • (A, B) = (A, B)` gives `orderOf u ≤ #Aut_{𝔽_p}(E)`;
* **`formAut_le_card_aut`**: for a reduced form of discriminant `t² − 4p`, `formAut ≤ #Aut_{𝔽_p}(E)` once the form
  `(A, 0, A)` forces `j(E) = 1728` and `(A, A, A)` forces `j(E) = 0`. The form `(A, 0, A)` has `t² + 4A² = 4p`, so
  `i = t/2A` has `i² = −1` in `𝔽_p` and `u = i` has order `4`; `(A, A, A)` has `t² + 3A² = 4p`, so `ζ = (t/A − 1)/2` has
  `ζ² + ζ + 1 = 0` and `u = −ζ` has order `6`; otherwise `u = −1` has order `2`.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve MulAction IsLocalRing

open scoped Classical

namespace RH.DeuringCount

variable {p : ℕ} [hp : Fact p.Prime]

/-- **The `j` of a lift at the one place reduces to the `j` of the curve over `𝔽_p`.** -/
theorem LiftAt.curve_j_eq (h5 : 5 ≤ p) (x : Model p) {β₀ : ((curve p x).baseChange (kbar p)).toAffine.Point →+
    ((curve p x).baseChange (kbar p)).toAffine.Point} (L : LiftAt p ((curve p x).baseChange (kbar p)) β₀) (J : ℤ)
    (hJ : @WeierstrassCurve.j _ _ (L.E'.map (place p).V.subtype) L.isElliptic = J) :
    @WeierstrassCurve.j _ _ (curve p x) (isElliptic_curve p h5 x) = J := by
  have := isElliptic_curve p h5 x
  have hU : IsUnit L.E'.Δ := (map_residue_Δ_ne_zero_iff L.E').mp L.hΔ
  have hE' : L.E'.IsElliptic := ⟨hU⟩
  have := L.isElliptic
  -- over `V`
  have h1 : (L.E'.map (place p).V.subtype).j = (place p).V.subtype L.E'.j := map_j _ _
  have hV : L.E'.j = (J : (place p).V) := by
    apply (place p).V.subtype_injective
    rw [← h1, hJ, map_intCast]
  -- the reduction
  have h2 : (L.E'.map (residue (place p).V)).j = residue (place p).V L.E'.j := map_j _ _
  have h3 : (L.v • L.E'.map (residue (place p).V)).j = (L.E'.map (residue (place p).V)).j := variableChange_j _ _
  have h4 : (L.v • L.E'.map (residue (place p).V)).j = (((curve p x).baseChange (kbar p)).map (place p).φ.toRingHom).j := by
    simp_rw [L.hv]
  have h6 : (((curve p x).baseChange (kbar p)).map (place p).φ.toRingHom).j =
      (place p).φ ((curve p x).baseChange (kbar p)).j := map_j _ _
  have h7 : ((curve p x).baseChange (kbar p)).j = algebraMap (ZMod p) (kbar p) (curve p x).j := map_j _ _
  have hk : ((curve p x).baseChange (kbar p)).j = (J : kbar p) := by
    apply (place p).φ.injective
    rw [← h6, ← h4, h3, h2, hV, map_intCast, map_intCast]
  rw [h7, ← map_intCast (algebraMap (ZMod p) (kbar p))] at hk
  exact (algebraMap (ZMod p) (kbar p)).injective hk

theorem curve_j_mul_Δ (h5 : 5 ≤ p) (x : Model p) :
    @WeierstrassCurve.j _ _ (curve p x) (isElliptic_curve p h5 x) * (-16 * (4 * x.1.1 ^ 3 + 27 * x.1.2 ^ 2)) =
      (-48 * x.1.1) ^ 3 := by
  have := isElliptic_curve p h5 x
  have hΔ : (curve p x).Δ = -16 * (4 * x.1.1 ^ 3 + 27 * x.1.2 ^ 2) := by
    simp only [curve, RH.TowerCancellation.shortW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  have hc : (curve p x).c₄ = -48 * x.1.1 := by
    simp only [curve, RH.TowerCancellation.shortW, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
    ring
  rw [← hΔ, ← hc, WeierstrassCurve.j, ← WeierstrassCurve.coe_Δ', mul_comm, ← mul_assoc, Units.mul_inv, one_mul]

/-- **`j = 1728` forces `B = 0`.** -/
theorem curve_a₆_eq_zero_of_j (h5 : 5 ≤ p) (x : Model p)
    (h : @WeierstrassCurve.j _ _ (curve p x) (isElliptic_curve p h5 x) = 1728) : x.1.2 = 0 := by
  have hj := curve_j_mul_Δ h5 x
  rw [h] at hj
  have h2 := two_ne_zero_zmod p h5
  have h3 := three_ne_zero_zmod p h5
  have : (2 : ZMod p) ^ 10 * 3 ^ 6 * x.1.2 ^ 2 = 0 := by linear_combination -hj
  simpa [h2, h3] using this

/-- **`j = 0` forces `A = 0`.** -/
theorem curve_a₄_eq_zero_of_j (h5 : 5 ≤ p) (x : Model p)
    (h : @WeierstrassCurve.j _ _ (curve p x) (isElliptic_curve p h5 x) = 0) : x.1.1 = 0 := by
  have hj := curve_j_mul_Δ h5 x
  rw [h] at hj
  have h2 := two_ne_zero_zmod p h5
  have h3 := three_ne_zero_zmod p h5
  have : (2 : ZMod p) ^ 12 * 3 ^ 3 * x.1.1 ^ 3 = 0 := by linear_combination hj
  simpa [h2, h3] using this

variable (p) in
/-- **A unit fixing the model bounds `#Aut` by its order.** -/
theorem orderOf_le_card_aut (h5 : 5 ≤ p) (x : Model p) (u : (ZMod p)ˣ) (hu : u • x = x) :
    orderOf u ≤ Nat.card (Aut p x) := by
  rw [← natCard_stabilizer_eq_aut p h5, ← Nat.card_zpowers]
  exact Subgroup.card_le_of_le (Subgroup.zpowers_le.2 (mem_stabilizer_iff.2 hu))

theorem smul_eq_self {x : Model p} {u : (ZMod p)ˣ} (h4 : (u : ZMod p) ^ 4 * x.1.1 = x.1.1)
    (h6 : (u : ZMod p) ^ 6 * x.1.2 = x.1.2) : u • x = x :=
  Subtype.ext (by rw [smul_val, h4, h6])

theorem orderOf_eq_of_val {u : (ZMod p)ˣ} {n : ℕ} (hn : 0 < n) (h1 : (u : ZMod p) ^ n = 1)
    (h2 : ∀ m < n, 0 < m → (u : ZMod p) ^ m ≠ 1) : orderOf u = n := by
  rw [orderOf_eq_iff hn]
  refine ⟨Units.ext (by rw [Units.val_pow_eq_pow_val, h1, Units.val_one]), fun m hm hm0 h => h2 m hm hm0 ?_⟩
  rw [← Units.val_pow_eq_pow_val, h, Units.val_one]

/-- **`formAut ≤ #Aut_{𝔽_p}(E)`.** -/
theorem formAut_le_card_aut (h5 : 5 ≤ p) {t : ℤ} (x : Model p) (f : ℤ × ℤ × ℤ) (hf : IsReducedForm (4 * p - t ^ 2) f)
    (hj4 : f.2.1 = 0 ∧ f.1 = f.2.2 → @WeierstrassCurve.j _ _ (curve p x) (isElliptic_curve p h5 x) = 1728)
    (hj6 : f.2.1 = f.1 ∧ f.1 = f.2.2 → @WeierstrassCurve.j _ _ (curve p x) (isElliptic_curve p h5 x) = 0) :
    formAut f ≤ Nat.card (Aut p x) := by
  obtain ⟨A, B, C⟩ := f
  obtain ⟨hA1, -, -, -, -, hdisc⟩ := hf
  simp only at hA1 hdisc hj4 hj6
  have h2 := two_ne_zero_zmod p h5
  have h3 := three_ne_zero_zmod p h5
  have hp0 : ((p : ℤ) : ZMod p) = 0 := by simp
  have hpZ := hp.out
  unfold formAut
  simp only
  split_ifs with h4 h6
  · -- `τ = i`
    obtain ⟨rfl, rfl⟩ := h4
    have hB := curve_a₆_eq_zero_of_j h5 x (hj4 ⟨rfl, rfl⟩)
    have hcast : ((t : ℤ) : ZMod p) ^ 2 = -4 * (A : ZMod p) ^ 2 := by
      have : t ^ 2 + 4 * A ^ 2 = 4 * (p : ℤ) := by linarith
      have := congrArg (Int.cast : ℤ → ZMod p) this
      push_cast at this
      rw [ZMod.natCast_self, mul_zero] at this
      linear_combination this
    have hA0 : (A : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      obtain ⟨k, hk⟩ := h0
      have hle : A ^ 2 ≤ p := by nlinarith
      have hk0 : 1 ≤ k := by
        by_contra hc; push Not at hc
        have : A ≤ 0 := by rw [hk]; nlinarith [hpZ.pos]
        omega
      have : (p : ℤ) ^ 2 ≤ A ^ 2 := by rw [hk]; nlinarith [hpZ.pos]
      have : (p : ℤ) ≤ 1 := by nlinarith [hpZ.pos]
      have := hpZ.two_le
      omega
    set i : ZMod p := (t : ZMod p) * (2 * (A : ZMod p))⁻¹ with hi
    have hi2 : i ^ 2 = -1 := by
      rw [hi, mul_pow, hcast, inv_pow]
      field_simp
      ring
    have hi0 : i ≠ 0 := by
      intro h0; rw [h0] at hi2
      have : (1 : ZMod p) = 0 := by linear_combination hi2
      exact one_ne_zero this
    have hfix : Units.mk0 i hi0 • x = x := smul_eq_self
      (by rw [Units.val_mk0, show i ^ 4 = (i ^ 2) ^ 2 by ring, hi2]; ring)
      (by rw [hB, mul_zero])
    have hord : orderOf (Units.mk0 i hi0) = 4 := by
      refine orderOf_eq_of_val (by norm_num) (by rw [Units.val_mk0, show i ^ 4 = (i ^ 2) ^ 2 by ring, hi2]; ring) ?_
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
    exact orderOf_le_card_aut p h5 x _ hfix
  · -- `τ = ρ`
    obtain ⟨rfl, rfl⟩ := h6
    have hA := curve_a₄_eq_zero_of_j h5 x (hj6 ⟨rfl, rfl⟩)
    have hcast : ((t : ℤ) : ZMod p) ^ 2 = -3 * (B : ZMod p) ^ 2 := by
      have : t ^ 2 + 3 * B ^ 2 = 4 * (p : ℤ) := by linarith
      have := congrArg (Int.cast : ℤ → ZMod p) this
      push_cast at this
      rw [ZMod.natCast_self, mul_zero] at this
      linear_combination this
    have hB0 : (B : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
      obtain ⟨k, hk⟩ := h0
      have hle : 3 * B ^ 2 ≤ 4 * p := by nlinarith
      have hk0 : 1 ≤ k := by
        by_contra hc; push Not at hc
        have : B ≤ 0 := by rw [hk]; nlinarith [hpZ.pos]
        omega
      have : (p : ℤ) ^ 2 ≤ B ^ 2 := by rw [hk]; nlinarith [hpZ.pos]
      have : 3 * (p : ℤ) ≤ 4 := by nlinarith [hpZ.pos]
      have := hpZ.two_le
      omega
    set ζ : ZMod p := ((t : ZMod p) * (B : ZMod p)⁻¹ - 1) / 2 with hζdef
    have hζ : ζ ^ 2 + ζ + 1 = 0 := by
      have hr : ((t : ZMod p) * (B : ZMod p)⁻¹) ^ 2 = -3 := by
        rw [mul_pow, hcast, inv_pow]; field_simp
      have e : (2 : ZMod p)⁻¹ * 2 = 1 := inv_mul_cancel₀ h2
      rw [hζdef]
      linear_combination (2 : ZMod p)⁻¹ ^ 2 * hr +
        (-((t : ZMod p) * (B : ZMod p)⁻¹ + 1) * (2 : ZMod p)⁻¹ - 1) * e
    have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
    have hu0 : -ζ ≠ 0 := by
      intro h0
      have : ζ = 0 := by linear_combination -h0
      rw [this] at hζ
      exact one_ne_zero (by linear_combination hζ)
    have h6' : (-ζ) ^ 6 = 1 := by linear_combination (ζ ^ 3 + 1) * hζ3
    have hfix : Units.mk0 (-ζ) hu0 • x = x := smul_eq_self (by rw [hA, mul_zero]) (by rw [Units.val_mk0, h6', one_mul])
    have hord : orderOf (Units.mk0 (-ζ) hu0) = 6 := by
      refine orderOf_eq_of_val (by norm_num) (by rw [Units.val_mk0, h6']) ?_
      intro m hm hm0
      rw [Units.val_mk0]
      interval_cases m
      · intro h
        exact one_ne_zero (by linear_combination hζ + ζ * h : (1 : ZMod p) = 0)
      · intro h
        exact h3 (by linear_combination (2 - ζ) * hζ + (ζ - 1) * h : (3 : ZMod p) = 0)
      · intro h
        exact h2 (by linear_combination -h - hζ3 : (2 : ZMod p) = 0)
      · intro h
        exact h3 (by linear_combination hζ - (ζ + 2) * h + ζ * (ζ + 2) * hζ3 : (3 : ZMod p) = 0)
      · intro h
        exact one_ne_zero (by linear_combination -ζ * hζ - (ζ + 1) * h - (ζ + 1) * ζ ^ 2 * hζ3 : (1 : ZMod p) = 0)
    rw [← hord]
    exact orderOf_le_card_aut p h5 x _ hfix
  · -- `u = −1`
    have hu0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.2 one_ne_zero
    have hfix : Units.mk0 (-1 : ZMod p) hu0 • x = x := smul_eq_self (by rw [Units.val_mk0]; ring) (by rw [Units.val_mk0]; ring)
    have hord : orderOf (Units.mk0 (-1 : ZMod p) hu0) = 2 := by
      refine orderOf_eq_of_val (by norm_num) (by rw [Units.val_mk0]; ring) ?_
      intro m hm hm0
      rw [Units.val_mk0]
      interval_cases m
      intro h
      exact h2 (by linear_combination -h)
    rw [← hord]
    exact orderOf_le_card_aut p h5 x _ hfix

end RH.DeuringCount
