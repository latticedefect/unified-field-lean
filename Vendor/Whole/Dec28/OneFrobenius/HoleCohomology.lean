import Vendor.Whole.Dec28.FrobeniusCount.TateTrace
import Vendor.Whole.Dec28.FrobeniusCount.HodgeSlope
import Vendor.Whole.Dec27.PastExtremal.Root
import Vendor.Whole.Dec25.CurveZeta.PointCounts

/-!
# The hole is cohomology

Tom, 2026-12-28: "you're not specultaing enough look at where we are", then "go ham claude its candy land here".

The root (`RH.PastExtremal.Step.Root`) reads a state of value `l` as the hole of mass `hole l / 4` and spin `√q / 2`.
`RH.HeckeHoles.kerrDelta_hole_eq_zero_iff` (December 18) says `r` is a horizon exactly when `2r` is a root of
`z² − λz + q`. Here the roots are named as Frobenius eigenvalues on the cohomology of a curve, degree by degree.

* **The vacuum is `H⁰ ⊕ H²`** (`vacuum_kerrDelta`, `step_vacuum_kerrDelta`, `vacuum_frobenius`): the vacuum's horizon
  function is `(r − ½)(r − q/2)`, so its two horizons are half of `1` and `q`. In the model `Λ 1` of `H*(E)` Frobenius
  fixes `1 ∈ H⁰` and acts by `q` on `H^{1,1}`.
* **A state is `H¹`** (`hole_kerrDelta_complex`, `state_frobenius`): inside the band the horizon function factors as
  `(r − π/2)(r − π̄/2)` over `ℂ`, with `π = holeShape q λ`; Frobenius acts by `π` on `dz` and by `π̄` on `dz̄`. Past
  extremal means the horizons sit on the circle `|r| = √q/2`, the spin.
* **Every curve over `𝔽_p` is a strict root** (`trace_sq_lt`, `curve_strictRoot`): Hasse's bound is strict over a prime
  field, since `a² = 4p` forces `p ∣ a` and then `p m² = 4`.
* **Over `𝔽_{pⁿ}` the curve is a root at `q = pⁿ`** (`curve_root_pow`): the state `αⁿ + βⁿ` is in the band. The edge is
  reached: a supersingular curve (`a_p = 0`) is extremal at `q = p²` (`supersingular_edge`).
* **The point count is the mass the state lacks** (`count_eq_mass_deficit`): `#W(𝔽_{pⁿ}) = 4(M_vac − M_state)` at
  `q = pⁿ`. This is `RH.CurveZeta.count_eq` read in holes.
* **Lefschetz on the Tate module, all three degrees** (`lefschetz_tate_pow`): `#W(𝔽_{pⁿ}) = 1 − tr(σⁿ | T_ℓ) +
  det(σⁿ | T_ℓ)`. `H⁰` gives `1`, `H¹ = T_ℓ` gives the trace, `H² = ⋀² T_ℓ` gives the determinant `pⁿ`: the vacuum's two
  horizons, doubled, are the `H⁰` and `H²` terms.

What was there, used by name: `RH.HeckeHoles.kerrDelta_hole`; `RH.PastExtremal.Step`, `Step.hole_vac`,
`Step.StrictRoot`, `Step.Root`; `RH.CMTorus.HodgeRing.holeShape`, `holeShape_normSq`, `frob_e`, `frob_eb`, `Fr_Hpq`,
`root_mul_conj`; `RH.FreyStitch.hasse_bound`; `RH.CurveZeta.powerSum`, `powerSum_eq`, `count_eq`, `trace_rep_pow`,
`frob₁` (December 25: the trace of `σⁿ` on `T_ℓ` is `pⁿ + 1 − #W(𝔽_{pⁿ})`, through the Fermat tree's
`trace_frobenius_tateModule_eq_card_add_one_sub`); `RH.FrobeniusCount.trace_frobenius_tateModule` (its determinant half,
the Fermat tree's `det_frobenius_tateModule_eq_card`).

**Triviality.** `vacuum_kerrDelta` and `count_eq_mass_deficit` are algebra on the tree's definitions: the content of
the second is `count_eq`. `hole_kerrDelta_complex` is the factorisation of a real quadratic over `ℂ`; the content is that
its roots are the `π` of the Hodge model. `trace_sq_lt` and `lefschetz_tate_pow` have content: the first is a
divisibility argument on top of Hasse, the second puts the Fermat tree's determinant `p` beside the December 25 trace.
-/

set_option autoImplicit false

noncomputable section

open WeierstrassCurve WeierstrassCurve.Affine

namespace RH.OneFrobenius

open RH.HeckeHoles RH.PastExtremal RH.CMTorus.HodgeRing

/-! ## 1. The vacuum is `H⁰ ⊕ H²` -/

/-- **The vacuum's horizon function**: `Δ = (r − ½)(r − q/2)`, horizons at half of `1` and `q`. -/
theorem vacuum_kerrDelta {q : ℝ} (hq : 0 ≤ q) (r : ℝ) :
    kerrDelta ((q + 1) / 4) (√q / 2) r = (r - 1 / 2) * (r - q / 2) := by
  rw [kerrDelta_hole hq]
  ring

/-- **The vacuum of every step** has its horizons at half of `1` and `q`. -/
theorem step_vacuum_kerrDelta (S : Step) (h0 : S.vac ≠ 0) (hq : 0 ≤ S.q) (r : ℝ) :
    kerrDelta (S.hole S.vac / 4) (√S.q / 2) r = (r - 1 / 2) * (r - S.q / 2) := by
  rw [Step.hole_vac h0]
  exact vacuum_kerrDelta hq r

/-- **Frobenius on `H⁰` and `H²` of the model curve**: it fixes `1` and acts by `q` on `H^{1,1}`. These are twice the
vacuum's horizons. -/
theorem vacuum_frobenius {a q : ℝ} (hb : a ^ 2 < 4 * q) {x : Λ 1} (hx : x ∈ Hpq 1 (holeShape q a - a) 1 1) :
    Fr 1 a q (1 : Λ 1) = 1 ∧ Fr 1 a q x = (q : ℂ) • x := by
  refine ⟨map_one _, ?_⟩
  rw [Fr_Hpq hb hx, pow_one, pow_one, root_mul_conj hb]

/-! ## 2. A state is `H¹` -/

/-- **A state's horizons are half its Frobenius eigenvalues**: inside the band, over `ℂ`,
`Δ(r) = (r − π/2)(r − π̄/2)` with `π = holeShape q λ`. -/
theorem hole_kerrDelta_complex {q a : ℝ} (hb : a ^ 2 ≤ 4 * q) (r : ℝ) :
    ((kerrDelta (a / 4) (√q / 2) r : ℝ) : ℂ) =
      ((r : ℂ) - holeShape q a / 2) * ((r : ℂ) - starRingEnd ℂ (holeShape q a) / 2) := by
  have hq : 0 ≤ q := by nlinarith [sq_nonneg a]
  have h1 : holeShape q a + starRingEnd ℂ (holeShape q a) = (a : ℂ) := by
    rw [Complex.add_conj, holeShape_re]
    push_cast
    ring
  have h2 : holeShape q a * starRingEnd ℂ (holeShape q a) = (q : ℂ) := by
    rw [Complex.mul_conj, holeShape_normSq (show RH.WaveDoors.Band a q from hb)]
  have hs : ((√q : ℝ) : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hq]
  unfold kerrDelta
  push_cast
  linear_combination (r / 2 : ℂ) * h1 + (1 / 4 : ℂ) * hs - (1 / 4 : ℂ) * h2

/-- **The state's two horizons, doubled, are the Frobenius eigenvalues on `H^{1,0}` and `H^{0,1}`.** -/
theorem state_frobenius {a q : ℝ} (hb : a ^ 2 < 4 * q) (r : ℝ) (i : Fin 1) :
    ((kerrDelta (a / 4) (√q / 2) r : ℝ) : ℂ) =
        ((r : ℂ) - holeShape q a / 2) * ((r : ℂ) - starRingEnd ℂ (holeShape q a) / 2) ∧
      frob 1 a q (e 1 (holeShape q a - a) i) = holeShape q a • e 1 (holeShape q a - a) i ∧
      frob 1 a q (eb 1 (holeShape q a - a) i) = starRingEnd ℂ (holeShape q a) • eb 1 (holeShape q a - a) i :=
  ⟨hole_kerrDelta_complex hb.le r, frob_e hb i, frob_eb hb i⟩

/-! ## 3. Every curve over a prime field is a strict root -/

variable {p : ℕ} [Fact p.Prime] (W : WeierstrassCurve (ZMod p)) [W.IsElliptic]

omit [Fact p.Prime] [W.IsElliptic] in
/-- December 25's trace is the Fermat tree's `traceOfFrobenius`. -/
theorem curveZeta_trace_eq : RH.CurveZeta.trace p W = W.traceOfFrobenius := by
  rw [RH.CurveZeta.trace, WeierstrassCurve.traceOfFrobenius, WeierstrassCurve.card, Nat.card_zmod]

/-- **Hasse is strict over a prime field**: `a_p² < 4p`. Equality would give `p ∣ a_p`, `a_p = p m`, `p m² = 4`. -/
theorem trace_sq_lt : ((W.traceOfFrobenius : ℤ) : ℝ) ^ 2 < 4 * (p : ℝ) := by
  have hp : p.Prime := Fact.out
  have hle := RH.FreyStitch.hasse_bound W
  rw [Nat.card_zmod] at hle
  have hne : W.traceOfFrobenius ^ 2 ≠ 4 * (p : ℤ) := by
    intro h
    have hdvd : (p : ℤ) ∣ W.traceOfFrobenius ^ 2 := ⟨4, by rw [h]; ring⟩
    obtain ⟨m, hm⟩ := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hdvd
    rw [hm] at h
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have h4 : (p : ℤ) * m ^ 2 = 4 := by
      apply mul_left_cancel₀ hp0
      linear_combination h
    have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
    have hm2 : m ^ 2 ≤ 2 := by nlinarith [sq_nonneg m]
    have hlo : -1 ≤ m := by nlinarith [sq_nonneg (m + 1)]
    have hhi : m ≤ 1 := by nlinarith [sq_nonneg (m - 1)]
    interval_cases m
    · have : p = 4 := by omega
      exact absurd (this ▸ hp) (by norm_num)
    · simp at h4
    · have : p = 4 := by omega
      exact absurd (this ▸ hp) (by norm_num)
  have hlt : W.traceOfFrobenius ^ 2 < 4 * (p : ℤ) := lt_of_le_of_ne hle hne
  exact_mod_cast hlt

/-- The step of one state at `q`: vacuum `q + 1`, the state `l`. -/
def curveStep (q l : ℝ) : Step := ⟨q, q + 1, {l}⟩

theorem curveStep_hole {q : ℝ} (hq : 0 ≤ q) (l : ℝ) : (curveStep q l).hole l = l := by
  unfold Step.hole curveStep
  field_simp

theorem curveStep_hole_vac {q : ℝ} (hq : 0 ≤ q) (l : ℝ) : (curveStep q l).hole (curveStep q l).vac = q + 1 :=
  Step.hole_vac (by unfold curveStep; dsimp; linarith)

/-- **Every elliptic curve over `𝔽_p` is a strict root**: its state `a_p` is strictly inside the band. -/
theorem curve_strictRoot : (curveStep p W.traceOfFrobenius).StrictRoot := by
  intro l hl
  rw [show l = W.traceOfFrobenius from hl, curveStep_hole (Nat.cast_nonneg p)]
  exact trace_sq_lt W

/-- **Over `𝔽_{pⁿ}` the curve is a root at `q = pⁿ`**: `(αⁿ + βⁿ)² ≤ 4pⁿ`. -/
theorem curve_root_pow (n : ℕ) :
    ((RH.CurveZeta.powerSum (RH.CurveZeta.trace p W) p n : ℤ) : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ n := by
  set a := RH.CurveZeta.trace p W
  have hb : ((a : ℤ) : ℝ) ^ 2 < 4 * (p : ℝ) := by
    rw [show a = W.traceOfFrobenius from curveZeta_trace_eq W]
    exact trace_sq_lt W
  have h1 : holeShape (p : ℝ) (a : ℝ) + starRingEnd ℂ (holeShape (p : ℝ) (a : ℝ)) = ((a : ℤ) : ℂ) := by
    rw [Complex.add_conj, holeShape_re]
    push_cast
    ring
  have h2 : holeShape (p : ℝ) (a : ℝ) * starRingEnd ℂ (holeShape (p : ℝ) (a : ℝ)) = (((p : ℕ) : ℤ) : ℂ) := by
    rw [Complex.mul_conj, holeShape_normSq (show RH.WaveDoors.Band (a : ℝ) (p : ℝ) from hb.le)]
    push_cast
    rfl
  have hpow := RH.CurveZeta.powerSum_eq h1 h2 n
  have hre : ((RH.CurveZeta.powerSum a p n : ℤ) : ℝ) = 2 * (holeShape (p : ℝ) (a : ℝ) ^ n).re := by
    have h := congrArg Complex.re hpow
    rw [← map_pow, Complex.add_re, Complex.conj_re] at h
    rw [show ((RH.CurveZeta.powerSum a p n : ℤ) : ℂ).re = ((RH.CurveZeta.powerSum a p n : ℤ) : ℝ) from
      Complex.intCast_re _] at h
    linarith
  rw [hre]
  have hsq := Complex.re_sq_le_normSq (holeShape (p : ℝ) (a : ℝ) ^ n)
  rw [map_pow, holeShape_normSq (show RH.WaveDoors.Band (a : ℝ) (p : ℝ) from hb.le)] at hsq
  nlinarith

omit [Fact p.Prime] [W.IsElliptic] in
/-- **A supersingular curve is extremal at `q = p²`**: with `a_p = 0`, `α² + β² = −2p` and `(−2p)² = 4p²`. -/
theorem supersingular_edge (h0 : RH.CurveZeta.trace p W = 0) :
    ((RH.CurveZeta.powerSum (RH.CurveZeta.trace p W) p 2 : ℤ) : ℝ) ^ 2 = 4 * (p : ℝ) ^ 2 := by
  rw [h0]
  simp only [RH.CurveZeta.powerSum]
  push_cast
  ring

/-! ## 4. The point count is the mass the state lacks -/

/-- **`#W(𝔽_{pⁿ}) = 4(M_vac − M_state)`** at `q = pⁿ`, with `M = hole/4` and the state `αⁿ + βⁿ`. -/
theorem count_eq_mass_deficit {n : ℕ} (hn : n ≠ 0) :
    let S := curveStep ((p : ℝ) ^ n) (RH.CurveZeta.powerSum (RH.CurveZeta.trace p W) p n : ℤ)
    ((RH.CurveZeta.count p W n : ℕ) : ℝ) =
      4 * (S.hole S.vac / 4 - S.hole (RH.CurveZeta.powerSum (RH.CurveZeta.trace p W) p n : ℤ) / 4) := by
  intro S
  have hq : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  rw [curveStep_hole_vac hq, curveStep_hole hq]
  have h := RH.CurveZeta.count_eq p W hn
  have h' : ((RH.CurveZeta.count p W n : ℕ) : ℝ) =
      (p : ℝ) ^ n + 1 - ((RH.CurveZeta.powerSum (RH.CurveZeta.trace p W) p n : ℤ) : ℝ) := by
    exact_mod_cast h
  rw [h']
  ring

/-! ## 5. Lefschetz on the Tate module, all three degrees -/

open scoped Classical in
/-- **`#W(𝔽_{pⁿ}) = 1 − tr(σⁿ | T_ℓ) + det(σⁿ | T_ℓ)`** for every prime `ℓ ≠ p` and `n ≥ 1`: `H⁰`, `H¹ = T_ℓ`,
`H² = ⋀² T_ℓ`. -/
theorem lefschetz_tate_pow (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : ZMod p) ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    ((RH.CurveZeta.count p W n : ℤ) : ℤ_[ℓ]) =
      1 - LinearMap.trace ℤ_[ℓ] _ ((TateModule.rep ℓ (Affine.baseChange W (AlgebraicClosure (GaloisField p n))).Point
          Gal(AlgebraicClosure (GaloisField p n)/ZMod p) (RH.CurveZeta.frob₁ p n)) ^ n) +
        LinearMap.det ((TateModule.rep ℓ (Affine.baseChange W (AlgebraicClosure (GaloisField p n))).Point
          Gal(AlgebraicClosure (GaloisField p n)/ZMod p) (RH.CurveZeta.frob₁ p n)) ^ n) := by
  have htr := RH.CurveZeta.trace_rep_pow p hn W ℓ hℓ
  have hdet := (RH.FrobeniusCount.trace_frobenius_tateModule (k := AlgebraicClosure (GaloisField p n)) W ℓ hℓ).2
  rw [htr, map_pow]
  rw [show RH.CurveZeta.frob₁ p n =
      FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (AlgebraicClosure (GaloisField p n)) from rfl, hdet]
  push_cast
  ring

end RH.OneFrobenius
