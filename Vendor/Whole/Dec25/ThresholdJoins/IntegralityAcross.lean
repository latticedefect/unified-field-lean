import Vendor.Whole.Dec25.ThresholdJoins.AreaGap
import Vendor.Whole.Dec24.PlaneJoins.TriangleStar
import Vendor.Whole.Dec24.PlaneJoins.IsogenyBoost

/-!
# The integrality gap `1/42` carried into the curve group and the spectral group

For whole numbers, `1/p + 1/q + 1/r < 1` forces `1/p + 1/q + 1/r ≤ 41/42`. That gap of `1/42` is a fact about integers (it is
what makes abc give Fermat–Catalan uniformly). Here the same constant is carried, literally, into three other places:

* **A, curves.** `degree_le_84`: if `d` copies of the `(p, q, s)` orbifold have the area of a closed surface of genus `g`, then
  `d ≤ 84 (g − 1)`, Hurwitz's bound. `degree_eq_84_iff`: for `d > 0` and `p ≤ q ≤ s`, equality holds exactly at `(2, 3, 7)` (proved for finite orders only; the types with a cusp are not covered by this statement).
  Klein's `168 = 84 · (3 − 1)` is the `example`.
* **B, the trace formula.** `identityKernel_ge`: the identity term of Selberg's formula is at least `r tanh(π r)/84` on every
  hyperbolic triangle group, with equality at `(2, 3, 7)` (`identityKernel_klein`).
* **C, the ladder's gap.** `ladderGap_ge`: `π/(168 A) ≤ ladderGap n A` for every `n > 6`, with equality at `n = 7`
  (`ladderGap_seven`); `ladder_massGap_uniform` puts it under the Dirichlet energy, and `triangle_massGap` does the same for
  every hyperbolic triple `(p, q, r)`, cusps allowed.
* **D, the Ramanujan shape.** `endo_disc_ge_three`: an endomorphism of prime degree `p` and trace `t`, with a non-negative
  height that it multiplies by `p`, has `4p − t² ≥ 3`; `endo_disc_sharp` reaches `3`. This one does not use `1/42`: its integrality
  is that `t` is a whole number and `p` is not a square.

## Used by name

* `RH.AbcRow.sum_inv_le` (`Vendor/Whole/Dec14/AbcRow/AbcRow.lean`), through `RH.ThresholdJoins.invOrd_sum_le` and
  `groupArea_ge_klein` (`AreaGap.lean` beside this file), which add the cusps.
* `genus_of_degree_vendored`, `klein_riemann_hurwitz_vendored`, `groupArea_klein_vendored`,
  `groupArea_bolza_vendored`, `groupArea_pos_vendored`, `invOrd_coe_vendored` (`Vendor/Nov03/TriangleFamily.lean`) and the definitions `groupArea`,
  `surfaceArea`, `identityKernel`, `TriType.IsHyperbolic` (`Definitions/Def_RH_Triangle_TriangleFamily.lean`).
* `LadderGap.ladderGap`, `ladderGap_eq`, `ladderGap_lt`, `ladder_massGap`, `mckean_halfplane`, `excess_neg_iff`
  (`Vendor/Whole/Nov17/YmGapNewer/LadderGap.lean`), `RH.PlaneJoins.excess_groupArea` (`Vendor/Whole/Dec24/PlaneJoins/TriangleStar.lean`).
* `RH.PlaneJoins.endo_trace_sq_le`, `curve_endo_graphPositive` (`Vendor/Whole/Dec24/PlaneJoins/IsogenyBoost.lean`).

## How thin each statement is

* A is classical, and its proof is one line of arithmetic after `genus_of_degree_vendored` and the gap. The hypothesis is only the equality of
  areas: no surface, group or covering is built, and `d` is a real number. `0 ≤ d` is needed: the second `example` has `g = 0`,
  `d = −48`. The new part is the case of equality, a short search in whole numbers.
* B: `1/84` is the area `π/21` over `4π`; the factor `r tanh(π r) ≥ 0` is the same for every group. The content is the area. It
  bounds the identity term alone, not the elliptic, hyperbolic or cusp terms.
* C: the spectral side is McKean's quarter of the curvature. `ladderGap n A` is `κ/4` with `κ A = area/2`, so the content is again the minimal area
  `π/21`, at fixed `A`. At fixed curvature `−1` the bound is `1/4` for every triangle and the `1/42` is not seen. The functions
  have compact support in the half-plane (the universal cover): this is not a bound for the first eigenvalue of a quotient.
* D repeats the parity argument of `RH.HurwitzGauge.htr_sq_le_sub` (`Vendor/Whole/Dec25/HurwitzGauge/HurwitzPlaquette.lean`)
  on endomorphisms. A square degree must be left out: multiplication by `m` has `n = m²`, `t = 2m` and `4n − t² = 0`.

## What it teaches

The integrality gap `1/42` is a minimal area, `π/21`. So it sets the scale of every quantity of the triangle family that is
proportional to area: the order bound for curves, the leading term of the trace formula, the ladder's gap at fixed `A`. This is
the one place found (by searches of the tree, not by a theorem) where a uniform constant is carried from the integrality group to the others (`RH.HurwitzGauge.hurwitz_loop_gap` also
goes from whole numbers to a gap, but its constant depends on the prime). Nothing here touches Root II's open quantity.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ThresholdJoins

open RH.TriangleFamily Real MeasureTheory

/-! ## 0. Positive naturals as a triangle type; the case of equality -/

/-- Three positive naturals with `1/p + 1/q + 1/s < 1` are a hyperbolic type (each is at least `2`). -/
theorem isHyperbolic_of_sum_lt {p q s : ℕ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hyp : (1 / p + 1 / q + 1 / s : ℝ) < 1) : (⟨p, q, s⟩ : TriType).IsHyperbolic := by
  have hp' : (0 : ℝ) < 1 / p := by positivity
  have hq' : (0 : ℝ) < 1 / q := by positivity
  have hs' : (0 : ℝ) < 1 / s := by positivity
  have key : ∀ m : ℕ, 0 < m → (1 / m : ℝ) < 1 → (2 : ℕ∞) ≤ (m : ℕ∞) := by
    intro m hm h
    have h2 : 2 ≤ m := by
      by_contra hc
      have : m = 1 := by omega
      subst this
      norm_num at h
    exact_mod_cast h2
  refine ⟨key p hp (by linarith), key q hq (by linarith), key s hs (by linarith), ?_⟩
  show invOrd (p : ℕ∞) + invOrd (q : ℕ∞) + invOrd (s : ℕ∞) < 1
  rw [invOrd_coe_vendored, invOrd_coe_vendored, invOrd_coe_vendored]
  exact hyp

/-- **The gap is reached once**: for `p ≤ q ≤ r`, `1/p + 1/q + 1/r = 41/42` only at `(2, 3, 7)`. -/
theorem sum_inv_eq_iff {p q r : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hqr : q ≤ r) :
    (1 / p + 1 / q + 1 / r : ℝ) = 41 / 42 ↔ p = 2 ∧ q = 3 ∧ r = 7 := by
  constructor
  · intro h
    have hq : 0 < q := by omega
    have hr : 0 < r := by omega
    have hN : 42 * (q * r + p * r + p * q) = 41 * (p * q * r) := by
      have hp' : (p : ℝ) ≠ 0 := by positivity
      have hq' : (q : ℝ) ≠ 0 := by positivity
      have hr' : (r : ℝ) ≠ 0 := by positivity
      field_simp at h
      have : ((42 * (q * r + p * r + p * q) : ℕ) : ℝ) = ((41 * (p * q * r) : ℕ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
    have hqr0 : 0 < q * r := Nat.mul_pos hq hr
    have h1 : p * r ≤ q * r := Nat.mul_le_mul_right r hpq
    have h2 : p * q ≤ q * r := by nlinarith
    have hp3 : p ≤ 3 := by
      by_contra hc
      have h4 : 4 * (q * r) ≤ p * (q * r) := Nat.mul_le_mul_right _ (by omega)
      have : p * q * r = p * (q * r) := by ring
      omega
    interval_cases p
    · exfalso; nlinarith
    · have hq4 : q ≤ 4 := by
        by_contra hc
        have h5 : 5 * r ≤ q * r := Nat.mul_le_mul_right _ (by omega)
        have : 2 * q * r = 2 * (q * r) := by ring
        omega
      interval_cases q <;> omega
    · have hq3 : q ≤ 3 := by
        by_contra hc
        have h5 : 4 * r ≤ q * r := Nat.mul_le_mul_right _ (by omega)
        have : 3 * q * r = 3 * (q * r) := by ring
        omega
      interval_cases q; omega
  · rintro ⟨rfl, rfl, rfl⟩
    norm_num

/-! ## A. Hurwitz's `84 (g − 1)` -/

/-- **Hurwitz's bound, cusps allowed**: `d` copies of a hyperbolic triangle orbifold with the area of a closed surface of genus
`g` have `d ≤ 84 (g − 1)`. -/
theorem degree_le_84_of_isHyperbolic {T : TriType} (hT : T.IsHyperbolic) {d : ℝ} (hd : 0 ≤ d) {g : ℕ}
    (h : d * groupArea T.p T.q T.r = surfaceArea g) : d ≤ 84 * ((g : ℝ) - 1) := by
  have e := genus_of_degree_vendored T.p T.q T.r d g h
  have h42 := invOrd_sum_le hT.1 hT.2.1 hT.2.2.1 hT.2.2.2
  have h1 : d * (1 / 42) ≤ d * (1 - invOrd T.p - invOrd T.q - invOrd T.r) :=
    mul_le_mul_of_nonneg_left (by linarith) hd
  linarith

/-- **Hurwitz's bound** `d ≤ 84 (g − 1)`, from the integrality gap `1/42`. -/
theorem degree_le_84 {p q s : ℕ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hyp : (1 / p + 1 / q + 1 / s : ℝ) < 1) {d : ℝ} (hd : 0 ≤ d) {g : ℕ}
    (h : d * groupArea p q s = surfaceArea g) : d ≤ 84 * ((g : ℝ) - 1) :=
  degree_le_84_of_isHyperbolic (isHyperbolic_of_sum_lt hp hq hs hyp) hd h

/-- **Equality in Hurwitz's bound is `(2, 3, 7)`**, for `d > 0` and `p ≤ q ≤ s`. -/
theorem degree_eq_84_iff {p q s : ℕ} (hp : 0 < p) (hpq : p ≤ q) (hqs : q ≤ s) {d : ℝ} (hd : 0 < d) {g : ℕ}
    (h : d * groupArea p q s = surfaceArea g) : d = 84 * ((g : ℝ) - 1) ↔ p = 2 ∧ q = 3 ∧ s = 7 := by
  have e := genus_of_degree_vendored p q s d g h
  rw [invOrd_coe_vendored, invOrd_coe_vendored, invOrd_coe_vendored] at e
  rw [← sum_inv_eq_iff hp hpq hqs]
  constructor
  · intro h84
    have h0 : d * ((1 / p + 1 / q + 1 / s : ℝ) - 41 / 42) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact absurd h0 hd.ne'
    · linarith
  · intro hS
    have h1 : (1 - 1 / p - 1 / q - 1 / s : ℝ) = 1 / 42 := by linarith
    rw [h1] at e
    linarith

/-- **Klein's quartic is the case of equality**: `168` copies of `(2, 3, 7)` make genus `3`, and `168 = 84 · (3 − 1)`. -/
example : (168 : ℝ) * groupArea 2 3 7 = surfaceArea 3 ∧ (168 : ℝ) = 84 * (((3 : ℕ) : ℝ) - 1) :=
  ⟨klein_riemann_hurwitz_vendored, by norm_num⟩

/-- `0 ≤ d` cannot be dropped: at `(2, 3, 8)` with `g = 0` the areas give `d = −48`, which is more than `−84`. -/
example : (-48 : ℝ) * groupArea 2 3 8 = surfaceArea 0 ∧ ¬ (-48 : ℝ) ≤ 84 * (((0 : ℕ) : ℝ) - 1) := by
  refine ⟨?_, by norm_num⟩
  rw [groupArea_bolza_vendored, surfaceArea]
  push_cast
  ring

/-! ## B. The identity term of the trace formula -/

/-- `r tanh(π r) ≥ 0` for every real `r`. -/
theorem mul_tanh_pi_nonneg (r : ℝ) : 0 ≤ r * Real.tanh (π * r) := by
  rw [Real.tanh_eq_sinh_div_cosh, ← mul_div_assoc]
  refine div_nonneg ?_ (Real.cosh_pos _).le
  rcases le_total 0 r with hr | hr
  · exact mul_nonneg hr (Real.sinh_nonneg_iff.2 (by positivity))
  · exact mul_nonneg_of_nonpos_of_nonpos hr
      (Real.sinh_nonpos_iff.2 (mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hr))

/-- **The identity term, cusps allowed**: at least `r tanh(π r)/84` on every hyperbolic triangle group. -/
theorem identityKernel_ge_of_isHyperbolic {T : TriType} (hT : T.IsHyperbolic) (r : ℝ) :
    r * Real.tanh (π * r) / 84 ≤ identityKernel (groupArea T.p T.q T.r) r := by
  have hπ : 0 < π := Real.pi_pos
  have h1 : 1 / 84 ≤ groupArea T.p T.q T.r / (4 * π) := by
    rw [le_div_iff₀ (by positivity)]
    have := groupArea_ge_klein hT
    linarith
  unfold identityKernel
  calc r * Real.tanh (π * r) / 84 = 1 / 84 * (r * Real.tanh (π * r)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (mul_tanh_pi_nonneg r)

/-- **The identity term of the trace formula is uniform**: at least `r tanh(π r)/84` for every hyperbolic `(p, q, s)`. -/
theorem identityKernel_ge {p q s : ℕ} (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (hyp : (1 / p + 1 / q + 1 / s : ℝ) < 1) (r : ℝ) :
    r * Real.tanh (π * r) / 84 ≤ identityKernel (groupArea p q s) r :=
  identityKernel_ge_of_isHyperbolic (isHyperbolic_of_sum_lt hp hq hs hyp) r

/-- Equality at Klein's `(2, 3, 7)`, for every `r`. -/
theorem identityKernel_klein (r : ℝ) : identityKernel (groupArea 2 3 7) r = r * Real.tanh (π * r) / 84 := by
  rw [groupArea_klein_vendored, identityKernel]
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-! ## C. The ladder's gap -/

/-- The ladder's gap is the area of the `(2, 3, n)` orbifold over `8A`. -/
theorem ladderGap_eq_groupArea (n : ℕ) (A : ℝ) : LadderGap.ladderGap n A = groupArea 2 3 n / (8 * A) := by
  rw [LadderGap.ladderGap_eq, RH.PlaneJoins.excess_groupArea, neg_neg, div_div]
  congr 1
  ring

/-- The first rung: `ladderGap 7 A = π/(168 A)`. -/
theorem ladderGap_seven (A : ℝ) : LadderGap.ladderGap 7 A = π / (168 * A) := by
  have h : groupArea 2 3 ((7 : ℕ) : ℕ∞) = π / 21 := groupArea_klein_vendored
  rw [ladderGap_eq_groupArea, h, div_div]
  congr 1
  ring

/-- **The ladder's gap is at least `π/(168 A)`** on every rung `n > 6`. -/
theorem ladderGap_ge {n : ℕ} (hn : 6 < n) {A : ℝ} (hA : 0 < A) :
    π / (168 * A) ≤ LadderGap.ladderGap n A := by
  rw [← ladderGap_seven]
  rcases Nat.eq_or_lt_of_le (show 7 ≤ n by omega) with h | h
  · rw [← h]
  · exact (LadderGap.ladderGap_lt (by norm_num) h hA).le

/-- **One gap for the whole ladder**: `ladder_massGap` with the constant `π/(168 A)`, which does not depend on `n`. -/
theorem ladder_massGap_uniform {n : ℕ} (hn : 6 < n) {A κ : ℝ} (hA : 0 < A) (hκ : κ * A = -LadderGap.excess n)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (h0 : tsupport f ⊆ {p | 0 < p.2}) :
    π / (168 * A) * ∫ p : ℝ × ℝ, f p ^ 2 / (κ * p.2 ^ 2) ≤
      ∫ p : ℝ × ℝ, (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2 := by
  have hex : LadderGap.excess n < 0 := (LadderGap.excess_neg_iff (by omega)).mpr hn
  have hκpos : 0 < κ := pos_of_mul_pos_left (by rw [hκ]; linarith) hA.le
  exact (mul_le_mul_of_nonneg_right (ladderGap_ge hn hA)
    (integral_nonneg fun p => by positivity)).trans (LadderGap.ladder_massGap hn hA hκ f hf hc h0)

/-- **The gap for every hyperbolic triangle, cusps allowed.** In the half-plane metric of curvature `−κ` in which the
`(p, q, r)` triangle (half the orbifold) has area `A`, the Dirichlet energy is at least `groupArea p q r/(8A)` times the squared
norm, and `π/(168 A)` is a lower bound for that constant, the same for every triangle. -/
theorem triangle_massGap {T : TriType} (hT : T.IsHyperbolic) {A κ : ℝ} (hA : 0 < A)
    (hκ : κ * A = groupArea T.p T.q T.r / 2)
    (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f) (h0 : tsupport f ⊆ {p | 0 < p.2}) :
    π / (168 * A) ≤ groupArea T.p T.q T.r / (8 * A) ∧
    groupArea T.p T.q T.r / (8 * A) * ∫ p : ℝ × ℝ, f p ^ 2 / (κ * p.2 ^ 2) ≤
      ∫ p : ℝ × ℝ, (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2 ∧
    π / (168 * A) * ∫ p : ℝ × ℝ, f p ^ 2 / (κ * p.2 ^ 2) ≤
      ∫ p : ℝ × ℝ, (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2 := by
  have harea := groupArea_pos_vendored hT
  have hκpos : 0 < κ := pos_of_mul_pos_left (by rw [hκ]; linarith) hA.le
  have hκne : κ ≠ 0 := hκpos.ne'
  have hAne : A ≠ 0 := hA.ne'
  have hge : π / (168 * A) ≤ groupArea T.p T.q T.r / (8 * A) := by
    have e : π / (168 * A) = π / 21 / (8 * A) := by
      rw [div_div]
      congr 1
      ring
    rw [e]
    exact div_le_div_of_nonneg_right (groupArea_ge_klein hT) (by positivity)
  have hgap : groupArea T.p T.q T.r / (8 * A) = κ / 4 := by
    have : groupArea T.p T.q T.r = 2 * (κ * A) := by linarith
    rw [this]
    field_simp
    ring
  have hint : ∫ p : ℝ × ℝ, f p ^ 2 / (κ * p.2 ^ 2) = κ⁻¹ * ∫ p : ℝ × ℝ, f p ^ 2 / p.2 ^ 2 := by
    rw [← integral_const_mul]
    congr 1 with p
    ring
  have hmain : groupArea T.p T.q T.r / (8 * A) * ∫ p : ℝ × ℝ, f p ^ 2 / (κ * p.2 ^ 2) ≤
      ∫ p : ℝ × ℝ, (fderiv ℝ f p (1, 0)) ^ 2 + (fderiv ℝ f p (0, 1)) ^ 2 := by
    refine le_trans (le_of_eq ?_) (LadderGap.mckean_halfplane f hf hc h0)
    rw [hgap, hint]
    field_simp
  exact ⟨hge, hmain, (mul_le_mul_of_nonneg_right hge (integral_nonneg fun p => by positivity)).trans hmain⟩

/-! ## D. The integrality margin on the Ramanujan shape -/

/-- For whole numbers, `t² ≤ 4n` with `n` not a square leaves a margin of `3` (the parity argument of
`RH.HurwitzGauge.htr_sq_le_sub`). -/
theorem disc_ge_three_of_sq_le {t n : ℤ} (hn : ¬ IsSquare n) (h : t ^ 2 ≤ 4 * n) : 3 ≤ 4 * n - t ^ 2 := by
  rcases Int.even_or_odd' t with ⟨k, hk | hk⟩
  · have e : t ^ 2 = 4 * (k * k) := by rw [hk]; ring
    have h3 : n ≠ k * k := fun h' => hn ⟨k, h'⟩
    omega
  · have e : t ^ 2 = 4 * (k * k + k) + 1 := by rw [hk]; ring
    omega

/-- **Height positivity and whole numbers**: under the hypotheses of `endo_trace_sq_le`, if the degree `n` is not a square then
`4n − t² ≥ 3`. -/
theorem endo_disc_ge_three_of_not_isSquare {G : Type*} [AddCommGroup G] {H : G → ℝ}
    (hH : ∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) (hpos : ∀ P, 0 ≤ H P) {α σ : G →+ G} {t n : ℤ}
    (hd : AddMonoidHom.IsDualPair α σ n) (hn : ¬ IsSquare n) (htr : α + σ = t • AddMonoidHom.id G)
    (h : ∀ P, H (α P) = n * H P) {P : G} (hP : 0 < H P) : 3 ≤ 4 * n - t ^ 2 := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hn ⟨0, rfl⟩
  have hb := RH.PlaneJoins.endo_trace_sq_le hH hpos hd hn0 htr h hP
  exact disc_ge_three_of_sq_le hn (by exact_mod_cast hb)

/-- **An endomorphism of prime degree `n` has `4n − t² ≥ 3`.** -/
theorem endo_disc_ge_three {G : Type*} [AddCommGroup G] {H : G → ℝ}
    (hH : ∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) (hpos : ∀ P, 0 ≤ H P) {α σ : G →+ G} {t : ℤ} {n : ℕ}
    (hp : n.Prime) (hd : AddMonoidHom.IsDualPair α σ (n : ℤ)) (htr : α + σ = t • AddMonoidHom.id G)
    (h : ∀ P, H (α P) = ((n : ℤ) : ℝ) * H P) {P : G} (hP : 0 < H P) : 3 ≤ 4 * (n : ℤ) - t ^ 2 :=
  endo_disc_ge_three_of_not_isSquare hH hpos hd (Nat.prime_iff_prime_int.1 hp).not_isSquare htr h hP

/-- **On an elliptic curve.** Every nonzero rational endomorphism over an algebraically closed field has a dual, a trace `t` and
a degree `n > 0`, and if `n` is not a square, any non-negative height with the parallelogram law and `H ∘ α = n · H`, positive
somewhere, gives `4n − t² ≥ 3`. The height is supplied by the caller: no curve with an endomorphism of non-square degree and such a
height is exhibited here (`endo_disc_sharp` meets the abstract statement on a lattice only). -/
theorem curve_endo_disc_ge_three {F : Type*} [Field F] (k : Type*) [Field k] [Algebra F k] [IsAlgClosed k]
    [DecidableEq k] (W : WeierstrassCurve F) [W.IsElliptic]
    {α : (W.baseChange k).toAffine.Point →+ (W.baseChange k).toAffine.Point}
    (hα : α ∈ WeierstrassCurve.rationalHomSet k W W) (hα0 : α ≠ 0) :
    ∃ σ ∈ WeierstrassCurve.rationalHomSet k W W, ∃ t n : ℤ, 0 < n ∧ AddMonoidHom.IsDualPair α σ n ∧
      α + σ = t • AddMonoidHom.id _ ∧
      (¬ IsSquare n → ∀ H : (W.baseChange k).toAffine.Point → ℝ,
        (∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) → (∀ P, 0 ≤ H P) → (∀ P, H (α P) = n * H P) →
        (∃ P, 0 < H P) → 3 ≤ 4 * n - t ^ 2) := by
  obtain ⟨σ, hσ, t, n, hn, hd, htr, hall⟩ := RH.PlaneJoins.curve_endo_graphPositive k W hα hα0
  refine ⟨σ, hσ, t, n, hn, hd, htr, fun hsq H hH hpos h hP => ?_⟩
  exact disc_ge_three_of_sq_le hsq (by exact_mod_cast (hall H hH hpos h hP).1)

/-- **The margin `3` is reached**, so the hypotheses of `endo_disc_ge_three` can be met: on the Eisenstein lattice `ℤ²` with the height
`a² − ab + b²`, multiplication by `2 + ω` has degree `3` and trace `3`. -/
theorem endo_disc_sharp : ∃ (H : ℤ × ℤ → ℝ) (α σ : ℤ × ℤ →+ ℤ × ℤ),
    (∀ P Q, H (P + Q) + H (P - Q) = 2 * H P + 2 * H Q) ∧ (∀ P, 0 ≤ H P) ∧
    AddMonoidHom.IsDualPair α σ ((3 : ℕ) : ℤ) ∧ α + σ = (3 : ℤ) • AddMonoidHom.id (ℤ × ℤ) ∧
    (∀ P, H (α P) = (((3 : ℕ) : ℤ) : ℝ) * H P) ∧ (∃ P, 0 < H P) ∧ 4 * ((3 : ℕ) : ℤ) - 3 ^ 2 = 3 := by
  refine ⟨fun P => (P.1 : ℝ) ^ 2 - P.1 * P.2 + (P.2 : ℝ) ^ 2,
    AddMonoidHom.mk' (fun P => (2 * P.1 - P.2, P.1 + P.2)) ?_,
    AddMonoidHom.mk' (fun P => (P.1 + P.2, 2 * P.2 - P.1)) ?_, ?_, ?_, ⟨?_, ?_⟩, ?_, ?_, ⟨(1, 0), ?_⟩, by norm_num⟩
  · intro P Q
    ext <;> simp <;> ring
  · intro P Q
    ext <;> simp <;> ring
  · intro P Q
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  · intro P
    show (0 : ℝ) ≤ (P.1 : ℝ) ^ 2 - P.1 * P.2 + (P.2 : ℝ) ^ 2
    nlinarith [sq_nonneg ((P.1 : ℝ) - P.2), sq_nonneg (P.1 : ℝ), sq_nonneg (P.2 : ℝ)]
  · intro P
    ext <;> simp <;> ring
  · intro P
    ext <;> simp <;> ring
  · refine AddMonoidHom.ext fun P => ?_
    ext <;> simp <;> ring
  · intro P
    simp only [AddMonoidHom.mk'_apply]
    push_cast
    ring
  · norm_num

end RH.ThresholdJoins

#print axioms RH.ThresholdJoins.sum_inv_eq_iff
#print axioms RH.ThresholdJoins.degree_le_84_of_isHyperbolic
#print axioms RH.ThresholdJoins.degree_le_84
#print axioms RH.ThresholdJoins.degree_eq_84_iff
#print axioms RH.ThresholdJoins.identityKernel_ge_of_isHyperbolic
#print axioms RH.ThresholdJoins.identityKernel_ge
#print axioms RH.ThresholdJoins.identityKernel_klein
#print axioms RH.ThresholdJoins.ladderGap_eq_groupArea
#print axioms RH.ThresholdJoins.ladderGap_seven
#print axioms RH.ThresholdJoins.ladderGap_ge
#print axioms RH.ThresholdJoins.ladder_massGap_uniform
#print axioms RH.ThresholdJoins.triangle_massGap
#print axioms RH.ThresholdJoins.endo_disc_ge_three_of_not_isSquare
#print axioms RH.ThresholdJoins.endo_disc_ge_three
#print axioms RH.ThresholdJoins.curve_endo_disc_ge_three
#print axioms RH.ThresholdJoins.endo_disc_sharp
