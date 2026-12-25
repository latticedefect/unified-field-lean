import Vendor.Whole.Dec24.DensityFunctional.WeakBSDProof
import Vendor.Whole.Dec24.DensityFunctional.RankJoins
import Vendor.Whole.Dec24.FourRows.FourRows
import OAI.NumberTheory.EllipticRank.Main

/-!
# What the rank statement of Birch and Swinnerton-Dyer proves, now that it is proved

Tom, 2026-12-25: "what else can we prove now that BSD is in", then "Prove them now". `weakBSD_rat` (`WeakBSDProof.lean`) proves
`RH.BsdRank.WeakBSD` for every elliptic curve over `ℚ`. The theorems of the tree that took it as a hypothesis are restated here without
it, and two new statements are joined: OpenAI's elliptic Riemann hypothesis, and the parity of the rank.

What is used, by name:
* `weakBSD_rat`, `order_curveL_eq_finrank` (`WeakBSDProof.lean`); `curveL`, `isLFunction_curveL`, `curveL_completion`,
  `analyticOrderAt_curveL_ne_top` (`EntireL.lean`).
* `OAI.NumberTheory.EllipticRank.arithmetic : Arithmetic` (openai/math, `OAI/NumberTheory/EllipticRank/Main.lean`, compiled with the
  weakBSD cone): for every elliptic `E` over `ℚ`, `HW.EllipticRH E`, every zero of a completion `Λ` of `E` is on `re s = 1`.
* `WeierstrassCurve.Affine.fg_point_of_numberField` (Stoll's Mordell–Weil theorem, `Vendor/Whole/Dec19/MordellWeil/Stoll`).
* `RH.BsdRank.card_le_order_of_linearIndependent`, `order_eq_zero_iff_forall_canon_eq_zero`, `order_pos_iff_exists_canon_pos`
  (`Dec20/BsdRank/RankEquality.lean`); `rank_eq_residue`, `rank_density` (`RankJoins.lean`); `RH.FourRows.order_fermatCubic`,
  `fermatCubic_finite`, `negCubicDiscr_fermatCubic` (`Dec24/FourRows/FourRows.lean`); `RH.MordellWeil.isElliptic_shortWeierstrass`.

What is proved here, for every elliptic curve `E` over `ℚ` and with no hypothesis:
* **`curveL_one_ne_zero_iff_finite`**: `L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite; **`curveL_one_eq_zero_iff`**: `L(E, 1) = 0`
  exactly when `E(ℚ)` has a point of infinite order.
* **`curveL_zero_re_eq_one`**: every zero of `L(E, s)` with `re s > 0` is on the line `re s = 1` (and `completion_zero_re_eq_one`
  for the completed function).
* **`sign_eq_neg_one_pow_rank`**: the sign `w` of the functional equation `Λ(2 − s) = w Λ(s)` is `(−1)^rank E(ℚ)`: the parity of the
  rank. `exists_sign`: the sign is `±1` and equals `(−1)^rank`. `rank_odd_of_sign`, `rank_even_of_sign`, and
  **`exists_infinite_order_of_sign`**: when the sign is `−1`, `E(ℚ)` has a point of infinite order.
* On `y² = x³ + Ax + B` with `4A³ + 27B² ≠ 0`, the five theorems of the tree that took `WeakBSD` as a hypothesis, without it:
  `card_le_order_unconditional`, `order_eq_zero_iff_unconditional`, `order_pos_iff_unconditional`, `rank_eq_residue_unconditional`,
  `rank_density_unconditional`.
* **`curveL_fermatCubic_one_ne_zero`**: `L(E, 1) ≠ 0` for `y² = x³ − 432`, from Fermat for cubes; `order_fermatCubic_unconditional`.

The analytic step of the parity: if `Λ(2 − s) = w Λ(s)` and `Λ` has order `m` at `1`, write `Λ(z) = (z − 1)^m g(z)` with `g(1) ≠ 0`;
then `(−1)^m g(2 − z) = w g(z)` near `1`, and at `z = 1` this is `w = (−1)^m` (`sign_eq_neg_one_pow_order`). The order of `Λ` at `1` is
the order of `L` (`analyticOrderAt_eq_of_eventuallyEq_mul`), since `N^{s/2} (2π)^{−s} Γ(s)` is analytic and not zero there
(`completionFactor_analyticAt`, `completionFactor_ne_zero`), and the order of `L` is the rank.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFunctional

open Filter Topology
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.HW

/-! ## 1. The sign of a functional equation and the order at its centre -/

/-- **The sign of a functional equation is fixed by the order at the centre.** If `Λ(2 − s) = w Λ(s)` and `Λ` is analytic of
order `m` at `1`, then `w = (−1)^m`. -/
theorem sign_eq_neg_one_pow_order {Λ : ℂ → ℂ} {w : ℂ} (hΛ : AnalyticAt ℂ Λ 1)
    (hw : ∀ s, Λ (2 - s) = w * Λ s) {m : ℕ} (hm : analyticOrderAt Λ 1 = m) :
    w = (-1) ^ m := by
  obtain ⟨g, hg, hg1, hfg⟩ := hΛ.analyticOrderAt_eq_natCast.1 hm
  have hrefl : Tendsto (fun z : ℂ => 2 - z) (𝓝 1) (𝓝 1) := by
    have h := ((continuous_const.sub continuous_id : Continuous fun z : ℂ => 2 - z)).tendsto 1
    norm_num at h
    exact h
  have hfg' := hrefl.eventually hfg
  have hzero : ∀ᶠ z in 𝓝[≠] (1 : ℂ), (-1 : ℂ) ^ m * g (2 - z) - w * g z = 0 := by
    filter_upwards [nhdsWithin_le_nhds hfg, nhdsWithin_le_nhds hfg', self_mem_nhdsWithin] with z h1 h2 hz
    have hz' : (z - 1) ^ m ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hz)
    have h := hw z
    rw [h1, h2] at h
    simp only [smul_eq_mul] at h
    have e : (2 - z - 1) = -(z - 1) := by ring
    rw [e, neg_pow] at h
    apply mul_left_cancel₀ hz'
    linear_combination h
  have hcont : ContinuousAt (fun z : ℂ => (-1 : ℂ) ^ m * g (2 - z) - w * g z) 1 := by
    have hg2 : ContinuousAt (fun z : ℂ => g (2 - z)) 1 :=
      hg.continuousAt.comp_of_eq (by fun_prop) (by norm_num)
    exact (continuousAt_const.mul hg2).sub (continuousAt_const.mul hg.continuousAt)
  have h1 : (-1 : ℂ) ^ m * g (2 - 1) - w * g 1 = 0 :=
    tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (hzero.mono fun z hz => hz.symm))
  have h2 : (-1 : ℂ) ^ m * g 1 = w * g 1 := by
    rw [show (2 : ℂ) - 1 = 1 by norm_num] at h1
    linear_combination h1
  exact (mul_right_cancel₀ hg1 h2).symm

/-- The factor at infinity of a completion: `Λ(s) = N^{s/2} (2π)^{−s} Γ(s) L(s)`. -/
def completionFactor (N : ℕ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s

theorem completionFactor_analyticAt {N : ℕ} (hN : 0 < N) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    AnalyticAt ℂ (completionFactor N) s₀ := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticAt (fun s hs => ?_) (hopen.mem_nhds hs₀)
  apply DifferentiableAt.differentiableWithinAt
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  refine ((DifferentiableAt.const_cpow (by fun_prop) (Or.inl hN0)).mul
    (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi))).mul ?_
  apply Complex.differentiableAt_Gamma
  intro m hm
  have h := congrArg Complex.re hm
  have hs' : 0 < s.re := hs
  simp at h
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

theorem completionFactor_ne_zero {N : ℕ} (hN : 0 < N) {s : ℂ} (hs : 0 < s.re) : completionFactor N s ≠ 0 := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  unfold completionFactor
  refine mul_ne_zero (mul_ne_zero ?_ ?_) (Complex.Gamma_ne_zero_of_re_pos hs)
  · rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  · rw [Ne, Complex.cpow_eq_zero_iff]; tauto

/-- A factor analytic and not zero at `1` does not change the order there. -/
theorem analyticOrderAt_eq_of_eventuallyEq_mul {Λ L F : ℂ → ℂ} (hF : AnalyticAt ℂ F 1) (hF1 : F 1 ≠ 0)
    (hL : AnalyticAt ℂ L 1) (h : Λ =ᶠ[𝓝 1] fun s => F s * L s) :
    analyticOrderAt Λ 1 = analyticOrderAt L 1 := by
  rw [analyticOrderAt_congr h, show (fun s => F s * L s) = F * L from rfl, analyticOrderAt_mul hF hL,
    hF.analyticOrderAt_eq_zero.2 hF1, zero_add]

/-! ## 2. The central value and the finiteness of `E(ℚ)` -/

section Central

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- By Mordell–Weil, the rank of `E(ℚ)` is `0` exactly when `E(ℚ)` is finite. -/
theorem finrank_eq_zero_iff_finite : Module.finrank ℤ E.toAffine.Point = 0 ↔ Finite E.toAffine.Point := by
  have hfg : AddGroup.FG E.toAffine.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  have : Module.Finite ℤ E.toAffine.Point := Module.Finite.iff_addGroup_fg.2 hfg
  rw [Module.finrank_eq_zero_iff_isTorsion]
  constructor
  · intro ht
    exact AddCommGroup.finite_of_fg_isAddTorsion _ fun P => by
      obtain ⟨a, ha⟩ := @ht P
      exact isOfFinAddOrder_iff_zsmul_eq_zero.2 ⟨a, nonZeroDivisors.coe_ne_zero a, ha⟩
  · intro hfin P
    obtain ⟨n, hn0, hn⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 (isOfFinAddOrder_of_finite P)
    exact ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn0⟩, hn⟩

/-- `L(E, 1) ≠ 0` exactly when the rank of `E(ℚ)` is `0`. -/
theorem curveL_one_ne_zero_iff_finrank_eq_zero :
    curveL E 1 ≠ 0 ↔ Module.finrank ℤ E.toAffine.Point = 0 := by
  have hA : AnalyticAt ℂ (curveL E) 1 := (isLFunction_curveL E).1.analyticAt 1
  rw [← hA.analyticOrderAt_eq_zero, ← Nat.cast_analyticOrderNatAt (analyticOrderAt_curveL_ne_top E),
    order_curveL_eq_finrank E, Nat.cast_eq_zero]

/-- **`L(E, 1) ≠ 0` exactly when `E(ℚ)` is finite**, for every elliptic curve over `ℚ`. -/
theorem curveL_one_ne_zero_iff_finite : curveL E 1 ≠ 0 ↔ Finite E.toAffine.Point :=
  (curveL_one_ne_zero_iff_finrank_eq_zero E).trans (finrank_eq_zero_iff_finite E)

/-- **`L(E, 1) = 0` exactly when `E(ℚ)` has a point of infinite order**, for every elliptic curve over `ℚ`. -/
theorem curveL_one_eq_zero_iff : curveL E 1 = 0 ↔ ∃ P : E.toAffine.Point, ¬IsOfFinAddOrder P := by
  have hfg : AddGroup.FG E.toAffine.Point := WeierstrassCurve.Affine.fg_point_of_numberField
  rw [← not_iff_not]
  push Not
  rw [curveL_one_ne_zero_iff_finite]
  exact ⟨fun h P => by have := h; exact isOfFinAddOrder_of_finite P,
    fun h => AddCommGroup.finite_of_fg_isAddTorsion _ h⟩

end Central

/-! ## 3. The elliptic Riemann hypothesis -/

section RiemannHypothesis

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- **Every zero of a completion of `L(E, s)` is on the line `re s = 1`**: OpenAI's `HW.EllipticRH`, on `curveL E`. -/
theorem completion_zero_re_eq_one {Λ : ℂ → ℂ} (hΛ : IsCompletion E (curveL E) Λ) {s : ℂ} (h0 : Λ s = 0) : s.re = 1 :=
  (OAI.NumberTheory.EllipticRank.arithmetic E inferInstance).2.1 (curveL E) Λ hΛ s h0

/-- **The Riemann hypothesis for `L(E, s)`**: every zero of `curveL E` with `re s > 0` is on the line `re s = 1`. -/
theorem curveL_zero_re_eq_one {s : ℂ} (hs : 0 < s.re) (h0 : curveL E s = 0) : s.re = 1 := by
  obtain ⟨Λ, hΛ⟩ := curveL_completion E
  obtain ⟨N, -, hform⟩ := hΛ.2.2.1
  exact completion_zero_re_eq_one E hΛ (by rw [hform s hs, h0, mul_zero])

end RiemannHypothesis

/-! ## 4. The parity of the rank -/

section Parity

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-- **The parity of the rank.** If `Λ` completes `L(E, s)` with `Λ(2 − s) = w Λ(s)`, then `w = (−1)^rank E(ℚ)`. -/
theorem sign_eq_neg_one_pow_rank {Λ : ℂ → ℂ} (hΛ : IsCompletion E (curveL E) Λ) {w : ℂ}
    (hw : ∀ s, Λ (2 - s) = w * Λ s) : w = (-1) ^ Module.finrank ℤ E.toAffine.Point := by
  obtain ⟨N, hN, hform⟩ := hΛ.2.2.1
  have hev : Λ =ᶠ[𝓝 1] fun s => completionFactor N s * curveL E s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℂ) ∈ {s : ℂ | 0 < s.re} by norm_num)] with s hs
    exact hform s hs
  have hord := analyticOrderAt_eq_of_eventuallyEq_mul (completionFactor_analyticAt hN (by norm_num))
    (completionFactor_ne_zero hN (by norm_num)) ((isLFunction_curveL E).1.analyticAt 1) hev
  rw [← Nat.cast_analyticOrderNatAt (analyticOrderAt_curveL_ne_top E), order_curveL_eq_finrank E] at hord
  exact sign_eq_neg_one_pow_order (hΛ.2.1.analyticAt 1) hw hord

/-- `L(E, s)` has a completion whose sign is `±1` and equal to `(−1)^rank E(ℚ)`. -/
theorem exists_sign : ∃ Λ : ℂ → ℂ, IsCompletion E (curveL E) Λ ∧ ∃ w : ℂ, (w = 1 ∨ w = -1) ∧
    (∀ s, Λ (2 - s) = w * Λ s) ∧ w = (-1) ^ Module.finrank ℤ E.toAffine.Point := by
  obtain ⟨Λ, hΛ⟩ := curveL_completion E
  obtain ⟨w, hw1, hw⟩ := hΛ.2.2.2
  exact ⟨Λ, hΛ, w, hw1, hw, sign_eq_neg_one_pow_rank E hΛ hw⟩

/-- Sign `−1`: the rank of `E(ℚ)` is odd. -/
theorem rank_odd_of_sign {Λ : ℂ → ℂ} (hΛ : IsCompletion E (curveL E) Λ) (hw : ∀ s, Λ (2 - s) = -Λ s) :
    Odd (Module.finrank ℤ E.toAffine.Point) := by
  have h := sign_eq_neg_one_pow_rank E hΛ (w := -1) fun s => by rw [hw s, neg_one_mul]
  exact (neg_one_pow_eq_neg_one_iff_odd (by norm_num : (-1 : ℂ) ≠ 1)).1 h.symm

/-- Sign `+1`: the rank of `E(ℚ)` is even. -/
theorem rank_even_of_sign {Λ : ℂ → ℂ} (hΛ : IsCompletion E (curveL E) Λ) (hw : ∀ s, Λ (2 - s) = Λ s) :
    Even (Module.finrank ℤ E.toAffine.Point) := by
  have h := sign_eq_neg_one_pow_rank E hΛ (w := 1) fun s => by rw [hw s, one_mul]
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℂ) ≠ 1)).1 h.symm

/-- **Sign `−1` gives a rational point of infinite order.** -/
theorem exists_infinite_order_of_sign {Λ : ℂ → ℂ} (hΛ : IsCompletion E (curveL E) Λ) (hw : ∀ s, Λ (2 - s) = -Λ s) :
    ∃ P : E.toAffine.Point, ¬IsOfFinAddOrder P := by
  have hodd := rank_odd_of_sign E hΛ hw
  have hne : Module.finrank ℤ E.toAffine.Point ≠ 0 := by
    rintro h0
    rw [h0] at hodd
    exact Nat.not_odd_zero hodd
  refine (curveL_one_eq_zero_iff E).1 ?_
  by_contra h
  exact hne ((curveL_one_ne_zero_iff_finrank_eq_zero E).1 h)

end Parity

/-! ## 5. The theorems that took `WeakBSD` as a hypothesis, without it -/

section ShortWeierstrass

open Alpoge.Corollaries RH.MordellWeil RH.BsdRank

variable {A B : ℤ}

/-- **Vanishing from points**, with no hypothesis: `m` independent rational points of `y² = x³ + Ax + B` force a zero of order at
least `m` at `1`. -/
theorem card_le_order_unconditional (hd : negCubicDiscr A B ≠ 0) {L : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (shortWeierstrass A B) L) {m : ℕ}
    {v : Fin m → ShortWeierstrassPoint A B} (hv : LinearIndependent ℤ v) :
    ((m : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt L 1 := by
  have := isElliptic_shortWeierstrass hd
  exact card_le_order_of_linearIndependent hd (weakBSD_rat _) hL hv

/-- With no hypothesis, a continuation of the `L`-series of `y² = x³ + Ax + B` has order `0` at `1` exactly when the canonical
height vanishes on every rational point. -/
theorem order_eq_zero_iff_unconditional (hd : negCubicDiscr A B ≠ 0) {L : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (shortWeierstrass A B) L) :
    meromorphicOrderAt L 1 = 0 ↔ ∀ P : ShortWeierstrassPoint A B, canon P = 0 := by
  have := isElliptic_shortWeierstrass hd
  exact order_eq_zero_iff_forall_canon_eq_zero hd (weakBSD_rat _) hL

/-- With no hypothesis, a continuation of the `L`-series of `y² = x³ + Ax + B` vanishes at `1` exactly when some rational point has
positive canonical height. -/
theorem order_pos_iff_unconditional (hd : negCubicDiscr A B ≠ 0) {L : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (shortWeierstrass A B) L) :
    0 < meromorphicOrderAt L 1 ↔ ∃ P : ShortWeierstrassPoint A B, 0 < canon P := by
  have := isElliptic_shortWeierstrass hd
  exact order_pos_iff_exists_canon_pos hd (weakBSD_rat _) hL

/-- With no hypothesis, `(s − 1) L′(s)/L(s) → rank A B` at `s = 1` for every continuation of the `L`-series of
`y² = x³ + Ax + B`. -/
theorem rank_eq_residue_unconditional (hd : negCubicDiscr A B ≠ 0) {L : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (shortWeierstrass A B) L) :
    Tendsto (fun s => (s - 1) * logDeriv L s) (𝓝[≠] 1) (𝓝 ((rank A B : ℕ) : ℂ)) := by
  have := isElliptic_shortWeierstrass hd
  exact rank_eq_residue (weakBSD_rat _) hL

/-- With no hypothesis, if a continuation of the `L`-series of `y² = x³ + Ax + B` is presented by densities, every continuation of
their excess has `(s − 1) E(s) → −rank A B` at `s = 1`. -/
theorem rank_density_unconditional (hd : negCubicDiscr A B ≠ 0) {L : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (shortWeierstrass A B) L) {c : Nat.Primes → ℝ} {G : ℂ → ℂ}
    (hP : Presentation L c G) :
    Continues c 1 (1 / 2) (fun u => logDeriv G u - logDeriv L u) ∧
      ∀ E : ℂ → ℂ, Continues c 1 (1 / 2) E →
        Tendsto (fun s => (s - 1) * E s) (𝓝[≠] 1) (𝓝 (-((rank A B : ℕ) : ℂ))) := by
  have := isElliptic_shortWeierstrass hd
  exact rank_density (weakBSD_rat _) hL hP

/-- `y² = x³ − 432` is an elliptic curve. -/
instance isElliptic_fermatCubic : (shortWeierstrass 0 (-432)).IsElliptic :=
  isElliptic_shortWeierstrass RH.FourRows.negCubicDiscr_fermatCubic

/-- With no hypothesis, every continuation of the `L`-series of `y² = x³ − 432` has order `0` at `1`. -/
theorem order_fermatCubic_unconditional {L : ℂ → ℂ}
    (hL : HasMeromorphicContinuation (shortWeierstrass 0 (-432)) L) : meromorphicOrderAt L 1 = 0 :=
  RH.FourRows.order_fermatCubic (weakBSD_rat _) hL

/-- **`L(E, 1) ≠ 0` for the Fermat cubic `y² = x³ − 432`**: Fermat for cubes leaves only the points `(12, ±36)` and the point at
infinity, so `E(ℚ)` is finite. -/
theorem curveL_fermatCubic_one_ne_zero : curveL (shortWeierstrass 0 (-432)) 1 ≠ 0 :=
  (curveL_one_ne_zero_iff_finite _).2 RH.FourRows.fermatCubic_finite

end ShortWeierstrass

end RH.DensityFunctional
