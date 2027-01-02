import Vendor.Whole.Dec30.MassRule.TurnCost
import Vendor.Whole.Dec28.FrobeniusCount.FixedPoints

/-!
# An elliptic curve over a finite field is a displacement in the crystal of light, and Hasse's bound says it is not faster than light

Tom, 2027-01-02: "there is also a lot of patterns we have, the balance, things relativistic equations =, frobenius summing and multiplying". The mass shell `E² = p² + m²` and Frobenius's `α + β = a`, `αβ = p` are one equation here, carried by a map.

**What the tree had**, used by name. The crystal of coloured light with its interval (`RH.ColourStack.interval`, `Fcc`), mass squared as energy squared less momentum squared (`RH.MassRule.energy_momentum`), and Dirac's equation for light that turns (`RH.TurnCost.pair_is_dirac`).
The degree `d` of an endomorphism of an elliptic curve, multiplicative and with the parallelogram law (the Fermat tree: `d_mul`, `d_para`, `d_eq_zero`), and `#E(𝔽_p) = deg(1 − π)` (`RH.FrobeniusCount.frobeniusTrace_eq_traceOfFrobenius`).
Near it: `RH.LightVortex.frobenius_mass` has the number `¾(4p − a²)` in Dirac's equation, and `RH.CMTorus.HodgeRing.deg_frob_line` the degree on `ℤ[π]`; neither has the displacement.

**The map.** `body φ ψ = (deg(φ + ψ), deg φ, deg ψ)`, three whole numbers, for two endomorphisms of a curve.
* **`degrees_interval`**: its interval is `4 deg φ deg ψ − t²`, `t = deg(φ + ψ) − deg φ − deg ψ`.
* **`never_faster`**: it is never negative: no two endomorphisms of a curve are faster than light. **`light_iff_dependent`**: it is light exactly if `mφ + nψ = 0` for whole `m`, `n` that are not both zero.
* `times_endomorphism`: to multiply both by `χ` is to stretch the displacement by `deg χ`; Frobenius stretches it by `p`.
* **`curve_vector`**: for `1` and `−π` it is `(#E(𝔽_p), 1, p)`. **`curve_body`**: its interval is `4p − a²`, and that is positive: the curve has a mass. **`hasse_iff_causal`**: Hasse's bound for a number `N` is that `(N, 1, q)` is not faster than light.
* `in_crystal_iff`, `double_in_crystal`: the vector is a place of the crystal exactly if `a` is even; twice the vector always is, and its steps are `2 − a` red, `2p − a` green, `a` blue.
* **`curve_energy`**: `3(4p − a²) = (#E + 1 + p)² − 4(x² + xy + y²)`, `x = #E − 1`, `y = 1 − p`: mass squared is energy squared less momentum squared, in numbers of points.
* **`one_mass`**: Dirac's equation with Frobenius's eigenvalue for the turn has the mass squared `¾` of this interval. So Dirac's mass of the turn and the crystal's `E² − p²` are one number of one displacement.
* `root_of_mass`: on the points of the curve `(2π − a)² = −(4p − a²)`: an endomorphism whose square is minus the interval.

**What it teaches.** Hasse's bound is a speed limit: the degrees of two endomorphisms add no faster than light allows. Light is two endomorphisms that depend on each other, and a curve over `𝔽_p` has a mass because Frobenius is no whole number.

**Triviality check.** That `4 deg φ deg ψ − t²` is not negative is that the degree is a positive form, which is Hasse's own proof and is known; the positivity used is the Fermat tree's. The interval of three numbers is Heron's form. New is that the two are one form, with the map.

**What it is not.** A particle. The speed of light of the crystal is the one chosen in `ColourStack`, and that a curve moves in the crystal is a reading. Nothing here is said of the waves of the modular surface, whose bound is constantterm/gln's (`RH.GLnWaves.ramanujan_of_gln`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightLight.CurveBody

open RH.ColourStack RH.MassRule RH.TurnCost WeierstrassCurve
open Thermo47 (Nhex)
open P2MW.S_WeierstrassCurve_dualIsogenyExistence_rationalEndSubring.WeierstrassCurve.DualExist
  (d d_para d_one d_mul d_neg d_zero d_eq_zero q_line q_zero)

/-! ## 1. Two endomorphisms of a curve -/

/-- The degree on a combination of two elements, for any function with the parallelogram law. -/
theorem q_comb {R : Type*} [Ring R] (q : R → ℤ) (para : ∀ a b : R, q (a + b) + q (a - b) = 2 * q a + 2 * q b) (a b : R) (m n : ℤ) :
    q ((m : R) * a + (n : R) * b) = m ^ 2 * q a + m * n * (q (a + b) - q a - q b) + n ^ 2 * q b := by
  have h0 := q_zero q para
  have h1 := q_line q para a b n
  have h2 := q_line q para 0 b n
  have h3 := q_line q para ((n : R) * b) a m
  rw [zero_add, zero_add, h0] at h2
  rw [add_comm ((n : R) * b) ((m : R) * a), add_comm ((n : R) * b) a, h1, h2] at h3
  rw [h3]; ring

section Pair

variable {F : Type*} [Field F] (k : Type*) [Field k] [Algebra F k] [IsAlgClosed k] [DecidableEq k] (W : WeierstrassCurve F) [W.IsElliptic]

/-- **The displacement of two endomorphisms of a curve**: the degrees of their sum and of each. -/
def body (φ ψ : AddMonoid.End (W.baseChange k).toAffine.Point) : Disp := ![d k W (φ + ψ), d k W φ, d k W ψ]

variable {φ ψ χ : AddMonoid.End (W.baseChange k).toAffine.Point}

theorem deg_nonneg (φ : AddMonoid.End (W.baseChange k).toAffine.Point) : 0 ≤ d k W φ := by
  unfold d; exact Int.natCast_nonneg _

theorem deg_comb (hφ : φ ∈ rationalEndSubring k W) (hψ : ψ ∈ rationalEndSubring k W) (m n : ℤ) :
    d k W ((m : AddMonoid.End (W.baseChange k).toAffine.Point) * φ + (n : AddMonoid.End (W.baseChange k).toAffine.Point) * ψ) =
      m ^ 2 * d k W φ + m * n * (d k W (φ + ψ) - d k W φ - d k W ψ) + n ^ 2 * d k W ψ :=
  q_comb (R := rationalEndSubring k W) (fun x => d k W x.1) (fun a b => d_para k W a.1 b.1 a.2 b.2) ⟨φ, hφ⟩ ⟨ψ, hψ⟩ m n

omit [IsAlgClosed k] [W.IsElliptic] in
/-- **The interval of two endomorphisms** is `4 deg φ deg ψ − t²`, with `t = deg(φ + ψ) − deg φ − deg ψ`. -/
theorem degrees_interval (φ ψ : AddMonoid.End (W.baseChange k).toAffine.Point) :
    interval (body k W φ ψ) = 4 * d k W φ * d k W ψ - (d k W (φ + ψ) - d k W φ - d k W ψ) ^ 2 := by
  simp only [interval, body, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- **No two endomorphisms of a curve are faster than light.** -/
theorem never_faster (hφ : φ ∈ rationalEndSubring k W) (hψ : ψ ∈ rationalEndSubring k W) : 0 ≤ interval (body k W φ ψ) := by
  rw [degrees_interval]
  rcases (deg_nonneg k W φ).eq_or_lt with h | h
  · have h0 := d_eq_zero k W hφ h.symm
    subst h0
    rw [zero_add, d_zero]; simp
  · have hc := deg_comb k W hφ hψ (-(d k W (φ + ψ) - d k W φ - d k W ψ)) (2 * d k W φ)
    have hn := deg_nonneg k W (((-(d k W (φ + ψ) - d k W φ - d k W ψ) : ℤ) : AddMonoid.End (W.baseChange k).toAffine.Point) * φ +
      ((2 * d k W φ : ℤ) : AddMonoid.End (W.baseChange k).toAffine.Point) * ψ)
    rw [hc] at hn
    refine nonneg_of_mul_nonneg_right (a := d k W φ) ?_ h
    linarith

/-- **They are light exactly if they depend on each other**: `mφ + nψ = 0` for whole numbers that are not both zero. -/
theorem light_iff_dependent (hφ : φ ∈ rationalEndSubring k W) (hψ : ψ ∈ rationalEndSubring k W) :
    interval (body k W φ ψ) = 0 ↔ ∃ m n : ℤ, (m ≠ 0 ∨ n ≠ 0) ∧
      (m : AddMonoid.End (W.baseChange k).toAffine.Point) * φ + (n : AddMonoid.End (W.baseChange k).toAffine.Point) * ψ = 0 := by
  have hmem : ∀ m n : ℤ, (m : AddMonoid.End (W.baseChange k).toAffine.Point) * φ + (n : AddMonoid.End (W.baseChange k).toAffine.Point) * ψ ∈ rationalEndSubring k W :=
    fun m n => add_mem (mul_mem (intCast_mem _ m) hφ) (mul_mem (intCast_mem _ n) hψ)
  rw [degrees_interval]
  constructor
  · intro h
    by_cases h0 : d k W φ = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [d_eq_zero k W hφ h0]; simp⟩
    · refine ⟨-(d k W (φ + ψ) - d k W φ - d k W ψ), 2 * d k W φ, Or.inr (mul_ne_zero two_ne_zero h0), d_eq_zero k W (hmem _ _) ?_⟩
      rw [deg_comb k W hφ hψ]
      linear_combination d k W φ * h
  · rintro ⟨m, n, hmn, h⟩
    have h1 := deg_comb k W hφ hψ m n
    rw [h, d_zero] at h1
    have h2 : d k W ((m : AddMonoid.End (W.baseChange k).toAffine.Point) * φ) = d k W ((n : AddMonoid.End (W.baseChange k).toAffine.Point) * ψ) := by
      rw [eq_neg_of_add_eq_zero_left h, d_neg k W _ (mul_mem (intCast_mem _ n) hψ)]
    rw [d_mul k W _ _ (intCast_mem _ m) hφ, d_mul k W _ _ (intCast_mem _ n) hψ, WeilPos.d_intCast, WeilPos.d_intCast] at h2
    rcases hmn with hm | hn
    · refine (mul_eq_zero.1 (?_ : m ^ 2 * (4 * d k W φ * d k W ψ - (d k W (φ + ψ) - d k W φ - d k W ψ) ^ 2) = 0)).resolve_left (pow_ne_zero 2 hm)
      by_cases hn : n = 0
      · subst hn
        have : d k W φ = 0 := by simpa [hm] using h2
        have h0 := d_eq_zero k W hφ this
        subst h0
        rw [zero_add, d_zero]; ring
      · refine (mul_eq_zero.1 (?_ : n ^ 2 * (m ^ 2 * (4 * d k W φ * d k W ψ - (d k W (φ + ψ) - d k W φ - d k W ψ) ^ 2)) = 0)).resolve_left (pow_ne_zero 2 hn)
        linear_combination (m * n * (d k W (φ + ψ) - d k W φ - d k W ψ) - m ^ 2 * d k W φ - n ^ 2 * d k W ψ) * h1 +
          (-(m ^ 2 * d k W φ) + n ^ 2 * d k W ψ) * h2
    · refine (mul_eq_zero.1 (?_ : n ^ 2 * (4 * d k W φ * d k W ψ - (d k W (φ + ψ) - d k W φ - d k W ψ) ^ 2) = 0)).resolve_left (pow_ne_zero 2 hn)
      by_cases hm : m = 0
      · subst hm
        have : d k W ψ = 0 := by simpa [hn] using h2.symm
        have h0 := d_eq_zero k W hψ this
        subst h0
        rw [add_zero, d_zero]; ring
      · refine (mul_eq_zero.1 (?_ : m ^ 2 * (n ^ 2 * (4 * d k W φ * d k W ψ - (d k W (φ + ψ) - d k W φ - d k W ψ) ^ 2)) = 0)).resolve_left (pow_ne_zero 2 hm)
        linear_combination (m * n * (d k W (φ + ψ) - d k W φ - d k W ψ) - m ^ 2 * d k W φ - n ^ 2 * d k W ψ) * h1 +
          (-(m ^ 2 * d k W φ) + n ^ 2 * d k W ψ) * h2

/-- **To multiply both by `χ` is to stretch the displacement by `deg χ`.** -/
theorem times_endomorphism (hχ : χ ∈ rationalEndSubring k W) (hφ : φ ∈ rationalEndSubring k W) (hψ : ψ ∈ rationalEndSubring k W) :
    body k W (χ * φ) (χ * ψ) = d k W χ • body k W φ ψ := by
  ext i
  fin_cases i <;> simp [body, ← mul_add, d_mul k W χ _ hχ hφ, d_mul k W χ _ hχ hψ, d_mul k W χ _ hχ (add_mem hφ hψ)]

end Pair

/-! ## 2. The curve and its Frobenius -/

section Curve

variable {p : ℕ} [hp : Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]

/-- **The displacement of a curve over `𝔽_p`**: `(#E(𝔽_p), 1, p)`. -/
def curveVec : Disp := ![(W.card : ℤ), 1, (p : ℤ)]

omit hp [W.IsElliptic] in
theorem card_eq [Fact p.Prime] : (W.card : ℤ) = p + 1 - W.traceOfFrobenius := by
  rw [WeierstrassCurve.traceOfFrobenius, Nat.card_zmod]; ring

/-- **It is the displacement of the two endomorphisms `1` and `−π`**: the degrees of `1 − π`, `1` and `π`. -/
theorem curve_vector {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod p) k] [IsAlgClosed k] [Algebra.IsAlgebraic (ZMod p) k] :
    body k W 1 (-WeilPos.frobeniusPoint k W) = curveVec W := by
  have hπ := WeilPos.frobeniusPoint_mem_rationalEndSubring k W
  have h1 : d k W (1 - WeilPos.frobeniusPoint k W) = (W.card : ℤ) := by
    rw [← RH.FrobeniusCount.card_fixed_eq_deg W, RH.FreyStitch.natCard_fixed_frobeniusPoint W]
  ext i
  fin_cases i
  · simpa [body, curveVec, ← sub_eq_add_neg] using h1
  · simpa [body, curveVec] using d_one k W
  · simp [body, curveVec, d_neg k W _ hπ, WeilPos.d_frobeniusPoint, ZMod.card]

/-- The interval of a number `N` of points at `q`. -/
theorem interval_points (N q : ℤ) : interval ![N, 1, q] = 4 * q - (q + 1 - N) ^ 2 := by
  simp only [interval, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- **Hasse's bound is that the displacement `(N, 1, q)` is not faster than light.** -/
theorem hasse_iff_causal (N q : ℕ) : |(N : ℝ) - (q + 1)| ≤ 2 * √(q : ℝ) ↔ 0 ≤ interval ![(N : ℤ), 1, (q : ℤ)] := by
  have hs : √(q : ℝ) ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg q)
  have e : ((interval ![(N : ℤ), 1, (q : ℤ)] : ℤ) : ℝ) = (2 * √(q : ℝ)) ^ 2 - ((N : ℝ) - (q + 1)) ^ 2 := by
    rw [interval_points]; push_cast; rw [mul_pow, hs]; ring
  rw [← Int.cast_nonneg_iff (R := ℝ), e, sub_nonneg, sq_le_sq, abs_of_nonneg (show (0 : ℝ) ≤ 2 * √(q : ℝ) by positivity)]

/-- **A curve over `𝔽_p` is slower than light**: the interval of `(#E(𝔽_p), 1, p)` is `4p − a²`, and it is positive. -/
theorem curve_body : interval (curveVec W) = 4 * p - W.traceOfFrobenius ^ 2 ∧ 0 < interval (curveVec W) := by
  classical
  have e : interval (curveVec W) = 4 * p - W.traceOfFrobenius ^ 2 := by
    rw [curveVec, interval_points, card_eq]; ring
  refine ⟨e, lt_of_le_of_ne ?_ fun h => ?_⟩
  · rw [← curve_vector W (k := AlgebraicClosure (ZMod p))]
    exact never_faster _ W (one_mem _) (neg_mem (WeilPos.frobeniusPoint_mem_rationalEndSubring _ W))
  · rw [e] at h
    have h2 : Even (W.traceOfFrobenius ^ 2) := ⟨2 * p, by linarith⟩
    obtain ⟨b, hb⟩ := (Int.even_pow' two_ne_zero).1 h2
    rw [hb] at h
    exact (Nat.prime_iff_prime_int.1 hp.out).not_isSquare ⟨b, by linarith⟩

/-- **Hasse's bound, derived from causality.** The degrees of `1` and `−π` are the displacement `(#E(𝔽_p), 1, p)`, no two endomorphisms
are faster than light because the degree is a positive form (`never_faster`), and the curve is not light (`curve_body`); so
`|#E(𝔽_p) − (p + 1)| < 2√p`. -/
theorem hasse_from_causality : |(W.card : ℝ) - (p + 1)| < 2 * √(p : ℝ) := by
  have hs : √(p : ℝ) ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg p)
  have e : ((interval (curveVec W) : ℤ) : ℝ) = (2 * √(p : ℝ)) ^ 2 - ((W.card : ℝ) - (p + 1)) ^ 2 := by
    rw [curveVec, interval_points]; push_cast; rw [mul_pow, hs]; ring
  have h : (0 : ℝ) < ((interval (curveVec W) : ℤ) : ℝ) := by exact_mod_cast (curve_body W).2
  rw [e, sub_pos] at h
  exact abs_lt_of_sq_lt_sq h (by positivity)

/-- **The displacement is a place of the crystal exactly if the trace is even.** -/
theorem in_crystal_iff : Fcc (curveVec W) ↔ Even W.traceOfFrobenius := by
  have h := card_eq W
  simp only [Fcc, curveVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.even_iff]
  omega

/-- **Twice the displacement always is one**, and its steps are `2 − a` red, `2p − a` green and `a` blue; a negative number is steps back in time. -/
theorem double_in_crystal : (2 : ℤ) • curveVec W = rgb (2 - W.traceOfFrobenius) (2 * p - W.traceOfFrobenius) W.traceOfFrobenius ∧ Fcc ((2 : ℤ) • curveVec W) := by
  have e : (2 : ℤ) • curveVec W = rgb (2 - W.traceOfFrobenius) (2 * p - W.traceOfFrobenius) W.traceOfFrobenius := by
    have h := card_eq W
    rw [rgb_eq]
    ext i
    fin_cases i <;> simp [curveVec] <;> linarith
  exact ⟨e, e ▸ rgb_fcc _ _ _⟩

/-- **Mass squared is energy squared less momentum squared, in numbers of points**: the energy is `#E + 1 + p`. From the crystal's `energy_momentum`. -/
theorem curve_energy : 3 * (4 * (p : ℤ) - W.traceOfFrobenius ^ 2) = ((W.card : ℤ) + 1 + p) ^ 2 - 4 * Nhex ((W.card : ℤ) - 1, 1 - p) := by
  have h := energy_momentum (double_in_crystal W).2
  have i2 : interval ((2 : ℤ) • curveVec W) = 4 * interval (curveVec W) := by
    simp only [interval, Pi.smul_apply, smul_eq_mul]; ring
  have hh : height ((2 : ℤ) • curveVec W) = (W.card : ℤ) + 1 + p := by
    have := two_height (double_in_crystal W).2
    simp only [curveVec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this ⊢
    linarith
  rw [i2, hh, (curve_body W).1] at h
  simp only [Nhex, plane, curveVec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h ⊢
  linarith

/-- **One mass**: for an eigenvalue `α` of Frobenius Dirac's equation for light that turns by `α` has, from its centre, the mass squared `¾` of the interval of the curve's displacement, at every momentum. -/
theorem one_mass : ∃ α : ℂ, α + (starRingEnd ℂ) α = W.traceOfFrobenius ∧ α * (starRingEnd ℂ) α = p ∧
    ∀ κ : Fin 3 → ℝ, (pair κ α + (α.re : ℂ) • 1) ^ 2 = ((3 / 4 * (interval (curveVec W) : ℝ) + ‖mom κ‖ ^ 2 : ℝ) : ℂ) • 1 := by
  obtain ⟨α, -, h1, h2, -⟩ := RH.FreyStitch.spin_circle (p := p) W
  rw [Nat.card_zmod] at h2
  have r1 : 2 * α.re = (W.traceOfFrobenius : ℝ) := by
    have := congrArg Complex.re h1
    simp at this; linarith
  have r2 : α.re ^ 2 + α.im ^ 2 = (p : ℝ) := by
    have := congrArg Complex.re h2
    simp at this; linarith
  have hm : 3 / 4 * (interval (curveVec W) : ℝ) = 3 * α.im ^ 2 := by
    rw [(curve_body W).1]; push_cast; rw [← r1, ← r2]; ring
  exact ⟨α, h1, h2, fun κ => by rw [(pair_is_dirac κ α).2, hm]⟩

/-- **A root of minus the mass squared**: on the points of the curve `(2π − a)² = −(4p − a²)`. -/
theorem root_of_mass {k : Type} [Field k] [DecidableEq k] [Algebra (ZMod p) k] [IsAlgClosed k] [Algebra.IsAlgebraic (ZMod p) k] :
    (2 * WeilPos.frobeniusPoint k W - (W.traceOfFrobenius : AddMonoid.End (W.baseChange k).toAffine.Point)) ^ 2 =
      ((-interval (curveVec W) : ℤ) : AddMonoid.End (W.baseChange k).toAffine.Point) := by
  have h := WeilPos.frobenius_charPoly k W
  rw [RH.FrobeniusCount.frobeniusTrace_eq_traceOfFrobenius, ZMod.card] at h
  have c := (Int.cast_commute W.traceOfFrobenius (WeilPos.frobeniusPoint k W)).eq
  rw [(curve_body W).1]
  push_cast at h ⊢
  generalize WeilPos.frobeniusPoint k W = x at *
  generalize (W.traceOfFrobenius : AddMonoid.End (W.baseChange k).toAffine.Point) = t at *
  generalize ((p : ℕ) : AddMonoid.End (W.baseChange k).toAffine.Point) = n at *
  have e : (2 * x - t) ^ 2 = 4 * (x * x - t * x + n) + 2 * (t * x - x * t) - (4 * n - t ^ 2) := by
    rw [pow_two, pow_two, sub_mul, mul_sub, mul_sub]; noncomm_ring
  rw [e, h, c, sub_self]; simp

end Curve

end RH.NightLight.CurveBody

#print axioms RH.NightLight.CurveBody.degrees_interval
#print axioms RH.NightLight.CurveBody.never_faster
#print axioms RH.NightLight.CurveBody.light_iff_dependent
#print axioms RH.NightLight.CurveBody.times_endomorphism
#print axioms RH.NightLight.CurveBody.curve_vector
#print axioms RH.NightLight.CurveBody.hasse_iff_causal
#print axioms RH.NightLight.CurveBody.curve_body
#print axioms RH.NightLight.CurveBody.in_crystal_iff
#print axioms RH.NightLight.CurveBody.double_in_crystal
#print axioms RH.NightLight.CurveBody.curve_energy
#print axioms RH.NightLight.CurveBody.one_mass
#print axioms RH.NightLight.CurveBody.root_of_mass
#print axioms RH.NightLight.CurveBody.hasse_from_causality
