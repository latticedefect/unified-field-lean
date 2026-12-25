import Vendor.Whole.Dec25.CurveZeta.LocalZeta
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDApplied
import OAI.NumberTheory.Transcendence.Modularity.GalEC.Model
import OAI.NumberTheory.Transcendence.Modularity.GalEC.RedPair
import Theorems.Thm_RH_riemann_hypothesis
import Vendor.Whole.Nov20.AlpoFormalism.TailsLandau

/-!
# The zeta function of an elliptic curve over `ℚ`, from its point counts: zeros on `Re s = ½, 3/2`, poles on `Re s = 1`

Tom, 2026-12-25 (after John Baez's "Post-Millennium Problem 1", whose third consequence of reciprocity and the Grand Riemann
hypothesis is that the zeta function of a variety has its zeros on the lines `Re s = (k + 1)/2` of even `k` and its poles on
those of odd `k`): "Build the join. State ζ(s)ζ(s−1)/L(E,s) from point counts; zeros on ½, 3/2, poles on 1".

**The zeta function.** For an elliptic curve `E` over `ℚ` and a prime `p`, let `Ẽ_p` be the reduction of a minimal model of
`E` at `p`, moved to `𝔽_p` (`redCurve`). At a prime of good reduction the local factor is Weil's, from the points over every
extension field: `Z_p(s) = exp (Σ_n #Ẽ_p(𝔽_{pⁿ}) p^{−ns}/n)` (`localZeta`). At the finitely many bad primes Mathlib's point
type counts only the nonsingular points of the singular cubic, so there the factor is the one of the motive,
`(1 − p^{−s})⁻¹ (1 − p^{1−s})⁻¹ (1 − ε_p p^{−s})` with `ε_p ∈ {1, −1, 0}` the reduction type (`zetaFactor`; the factor of `H¹`
is the inertia-invariant one, as in `L(E, s)`).

**What is proved, for every elliptic curve over `ℚ`, with no hypothesis.**
* `hasProd_zetaFactor`: for `Re s > 2` the Euler product of the local factors converges to
  `curveZeta E s = ζ(s) ζ(s − 1) / L(E, s)`. At good primes this is `localZeta_eq` (the point counts of `PointCounts.lean`,
  from the Fermat tree's Tate module), matched to Mathlib's local polynomial by OpenAI's `localPolynomial_eq` and
  `redPair_equiv`.
* `zeros_on_lines`: every zero with `Re s > 0` is on `Re s = ½` (a zero of `ζ(s)`, the line of `H⁰`) or `Re s = 3/2` (a zero
  of `ζ(s − 1)`, the line of `H²`); `L(E, s) ≠ 0` there, so they are zeros of the function, which is holomorphic there.
  From `RH.riemann_hypothesis` (Alpöge's proof, the tree's root) and OpenAI's Riemann hypothesis for `L(E, s)`.
* `poles_on_line`: every zero of `L(E, s)` with `Re s > 0` other than `s = 1` is on `Re s = 1` (the line of `H¹`), where
  `ζ(s) ζ(s − 1) ≠ 0`; it is a pole of `curveZeta E` of exactly its order as a zero of `L(E, s)`.
* `pole_one`: at `s = 1` the pole has order `rank E(ℚ) + 1`: one from `ζ(s)`, the rest from `L(E, s)` by the rank statement
  of Birch and Swinnerton-Dyer (`RH.DensityFunctional.order_curveL_eq_finrank`).
* `pole_two`: at `s = 2` a simple pole, from `ζ(s − 1)` (the motive `ℚ(−1)` of `H²`). It is on `Re s = 2`, not on a line
  `(k + 1)/2`: Baez's statement leaves out the poles of the Tate motives at the edges of their strips, `s = 1` for `H⁰` and
  `s = 2` for `H²`.

So in `Re s > 0` the zeros are on `½` and `3/2`, and the poles are on `Re s = 1` except the one simple pole at `s = 2`.

**Not trivial.** The function is not defined as `ζ(s)ζ(s−1)/L(E,s)`: at every good prime its factor is built from the counts
`#Ẽ_p(𝔽_{pⁿ})` for all `n`, and the identity needs `#Ẽ_p(𝔽_{pⁿ}) = pⁿ + 1 − αⁿ − βⁿ`, the genus-one Weil conjecture. The bad
factors are by definition the motive's; they are finitely many. The zero and pole statements combine two proofs that do not
know each other: Alpöge's for `ζ`, OpenAI's for `L(E, s)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CurveZeta

open Complex Filter Topology
open OAI.NumberTheory.RankCircuits.HW

variable (E : WeierstrassCurve ℚ) [E.IsElliptic]

/-! ## 1. The reduction at `p`, over `𝔽_p` -/

section Reduction

variable (p : ℕ) [Fact p.Prime]

/-- A minimal model of `E` over `ℚ_p`. -/
abbrev minModel : WeierstrassCurve ℚ_[p] := (E.baseChange ℚ_[p]).minimal ℤ_[p]

/-- The reduction at `p` of the minimal model, moved to `𝔽_p = ZMod p` along `ℤ_p / p ≃ 𝔽_p`. -/
def redCurve : WeierstrassCurve (ZMod p) :=
  ((minModel E p).reduction ℤ_[p]).map (PadicInt.residueField (p := p)).toRingHom

/-- Good reduction at `p`. -/
def Good : Prop := (minModel E p).HasGoodReduction ℤ_[p]

theorem isElliptic_redCurve (h : Good E p) : (redCurve E p).IsElliptic := by
  have h' := (WeierstrassCurve.hasGoodReduction_iff_isElliptic_reduction (R := ℤ_[p])).1 h
  refine (redCurve E p).isElliptic_iff.2 ?_
  rw [redCurve, WeierstrassCurve.map_Δ]
  exact (((minModel E p).reduction ℤ_[p]).isElliptic_iff.1 h').map _

/-- At a good prime OpenAI's local pair of `E` is `(a_p, p)` with `a_p = p + 1 − #Ẽ_p(𝔽_p)`. -/
theorem localPair_eq (h : Good E p) :
    OAI.NumberTheory.Transcendence.Modularity.EC.localPair ℤ_[p] (E.baseChange ℚ_[p]) =
      (trace p (redCurve E p), (p : ℤ)) := by
  have hE := isElliptic_redCurve E p h
  have h1 : OAI.NumberTheory.Transcendence.Modularity.EC.localPair ℤ_[p] (E.baseChange ℚ_[p]) =
      OAI.NumberTheory.Transcendence.Modularity.EC.redPair ((minModel E p).reduction ℤ_[p]) := rfl
  rw [h1, ← OAI.NumberTheory.Transcendence.Modularity.EC.redPair_equiv _ (PadicInt.residueField (p := p))]
  change OAI.NumberTheory.Transcendence.Modularity.EC.redPair (redCurve E p) = _
  have hΔ : (redCurve E p).Δ ≠ 0 := ((redCurve E p).isElliptic_iff.1 hE).ne_zero
  unfold OAI.NumberTheory.Transcendence.Modularity.EC.redPair
  rw [if_pos hΔ, Nat.card_zmod, trace]

end Reduction

/-- At a good prime the Euler factor of `L(E, s)` is `(1 − a_p p^{−s} + p·p^{−2s})⁻¹`. -/
theorem localFactor_eq (q : Nat.Primes) [Fact (q : ℕ).Prime] (h : Good E q) (s : ℂ) :
    localFactor E s q = (1 - (trace q (redCurve E q) : ℂ) * (q : ℂ) ^ (-s) + (q : ℂ) * ((q : ℂ) ^ (-s)) ^ 2)⁻¹ := by
  unfold localFactor
  simp only []
  rw [OAI.NumberTheory.Transcendence.Modularity.EC.localPolynomial_eq, localPair_eq E q h]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_one, Polynomial.eval₂_mul,
    Polynomial.eval₂_X, Polynomial.eval₂_X_pow]
  erw [Polynomial.eval₂_C, Polynomial.eval₂_C]
  simp only [eq_intCast, Int.cast_natCast]

/-! ## 2. The zeta function and its Euler product -/

open scoped Classical in
/-- **The local factor of the zeta function of `E` at `q`**: Weil's, from the point counts over every `𝔽_{qⁿ}`, at a good
prime; the motive's at a bad prime. -/
def zetaFactor (s : ℂ) (q : Nat.Primes) : ℂ :=
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  if Good E q then localZeta q (redCurve E q) s
  else (1 - (q : ℂ) ^ (-s))⁻¹ * (1 - (q : ℂ) ^ (-(s - 1)))⁻¹ * (localFactor E s q)⁻¹

theorem zetaFactor_eq {s : ℂ} (hs : 2 < s.re) (q : Nat.Primes) :
    zetaFactor E s q = (1 - (q : ℂ) ^ (-s))⁻¹ * (1 - (q : ℂ) ^ (-(s - 1)))⁻¹ * (localFactor E s q)⁻¹ := by
  haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
  unfold zetaFactor
  split_ifs with h
  · haveI := isElliptic_redCurve E q h
    rw [localZeta_eq q (redCurve E q) hs, localFactor_eq E q h s, inv_inv]
  · rfl

/-- **The zeta function of `E` over `ℚ`, continued to `ℂ`**: `ζ(s) ζ(s − 1) / L(E, s)`. -/
def curveZeta (s : ℂ) : ℂ := riemannZeta s * riemannZeta (s - 1) / RH.DensityFunctional.curveL E s

/-- `L(E, s) ≠ 0` off the line `Re s = 1`, right of `0` (OpenAI's Riemann hypothesis for `L(E, s)`). -/
theorem curveL_ne_zero {s : ℂ} (hs : 0 < s.re) (h1 : s.re ≠ 1) : RH.DensityFunctional.curveL E s ≠ 0 :=
  fun h => h1 (RH.DensityFunctional.curveL_zero_re_eq_one E hs h)

/-- **The Euler product of the point counts is `ζ(s) ζ(s − 1) / L(E, s)`**, for `Re s > 2`. -/
theorem hasProd_zetaFactor {s : ℂ} (hs : 2 < s.re) : HasProd (zetaFactor E s) (curveZeta E s) := by
  have hf : zetaFactor E s = fun q : Nat.Primes =>
      (1 - (q : ℂ) ^ (-s))⁻¹ * (1 - (q : ℂ) ^ (-(s - 1)))⁻¹ * (localFactor E s q)⁻¹ :=
    funext (zetaFactor_eq E hs)
  rw [hf]
  have h1 := riemannZeta_eulerProduct_hasProd (s := s) (by linarith)
  have h2 := riemannZeta_eulerProduct_hasProd (s := s - 1) (by rw [Complex.sub_re, Complex.one_re]; linarith)
  have hL := (RH.DensityFunctional.isLFunction_curveL E).2 s (by linarith)
  have h3 := hL.inv₀ (curveL_ne_zero E (by linarith) (by linarith))
  have := (h1.mul h2).mul h3
  rw [curveZeta, div_eq_mul_inv]
  exact this

/-! ## 3. Zeros on `Re s = ½` and `Re s = 3/2` -/

/-- A zero of `ζ` right of `0` is on `Re s = ½` (`RH.riemann_hypothesis`). -/
theorem zeta_zero_re {s : ℂ} (hs : 0 < s.re) (h : riemannZeta s = 0) : s.re = 1 / 2 := by
  refine RH.riemann_hypothesis s h ?_ ?_
  · rintro ⟨n, rfl⟩
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    simp at hs
    linarith
  · rintro rfl
    exact riemannZeta_one_ne_zero h

/-- A zero of `ζ(s − 1)` right of `0` is on `Re s = 3/2`. -/
theorem zeta_sub_one_zero_re {s : ℂ} (hs : 0 < s.re) (h : riemannZeta (s - 1) = 0) : s.re = 3 / 2 := by
  have := RH.riemann_hypothesis (s - 1) h ?_ ?_
  · rw [Complex.sub_re, Complex.one_re] at this
    linarith
  · rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    simp at hre
    linarith
  · intro h1
    rw [h1] at h
    exact riemannZeta_one_ne_zero h

theorem differentiableAt_curveZeta {s : ℂ} (hs1 : s ≠ 1) (hs2 : s - 1 ≠ 1)
    (hL : RH.DensityFunctional.curveL E s ≠ 0) : DifferentiableAt ℂ (curveZeta E) s := by
  have h1 := differentiableAt_riemannZeta hs1
  have h2 : DifferentiableAt ℂ (fun w => riemannZeta (w - 1)) s :=
    (differentiableAt_riemannZeta hs2).comp s (differentiableAt_id.sub_const 1)
  exact (h1.mul h2).div ((RH.DensityFunctional.isLFunction_curveL E).1 s) hL

/-- **The zeros are on `Re s = ½` and `Re s = 3/2`.** Right of `0`, every zero of the numerator `ζ(s) ζ(s − 1)` is on one
of the two lines, `L(E, s)` does not vanish there, and `curveZeta E` is holomorphic and zero there. -/
theorem zeros_on_lines {s : ℂ} (hs : 0 < s.re) (h0 : riemannZeta s * riemannZeta (s - 1) = 0) :
    (s.re = 1 / 2 ∨ s.re = 3 / 2) ∧ RH.DensityFunctional.curveL E s ≠ 0 ∧ curveZeta E s = 0 ∧
      DifferentiableAt ℂ (curveZeta E) s := by
  have hre : s.re = 1 / 2 ∨ s.re = 3 / 2 := by
    rcases mul_eq_zero.1 h0 with h | h
    · exact Or.inl (zeta_zero_re hs h)
    · exact Or.inr (zeta_sub_one_zero_re hs h)
  have hL : RH.DensityFunctional.curveL E s ≠ 0 :=
    curveL_ne_zero E hs (by rcases hre with h | h <;> rw [h] <;> norm_num)
  refine ⟨hre, hL, by rw [curveZeta, h0, zero_div], ?_⟩
  have hs1 : s ≠ 1 := by
    rintro rfl
    rcases hre with h | h <;> norm_num at h
  have hs2 : s - 1 ≠ 1 := by
    intro h
    have : s.re = 2 := by
      have := congrArg Complex.re h
      rw [Complex.sub_re, Complex.one_re] at this
      linarith
    rcases hre with h | h <;> linarith
  exact differentiableAt_curveZeta E hs1 hs2 hL

/-! ## 4. Poles on `Re s = 1`, and at `s = 2` -/

/-- A quotient `N / L` with `N(s) ≠ 0` and `L` analytic of finite order `m` at `s` has a pole of order exactly `m`:
`(w − s)ᵐ N(w)/L(w)` tends to a nonzero limit. -/
theorem tendsto_mul_pow_div {N L : ℂ → ℂ} {s : ℂ} (hN : ContinuousAt N s) (hNs : N s ≠ 0) (hL : AnalyticAt ℂ L s)
    (hfin : analyticOrderAt L s ≠ ⊤) :
    ∃ c ≠ 0, Tendsto (fun w => (w - s) ^ analyticOrderNatAt L s * (N w / L w)) (𝓝[≠] s) (𝓝 c) := by
  obtain ⟨g, hg, hgs, hev⟩ := hL.analyticOrderAt_eq_natCast.1 (Nat.cast_analyticOrderNatAt hfin).symm
  refine ⟨N s / g s, div_ne_zero hNs hgs, ?_⟩
  have hlim : Tendsto (fun w => N w / g w) (𝓝[≠] s) (𝓝 (N s / g s)) :=
    ((hN.div hg.continuousAt hgs).tendsto).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with w hw hws
  rw [hw, smul_eq_mul]
  have : (w - s) ^ analyticOrderNatAt L s ≠ 0 := pow_ne_zero _ (sub_ne_zero.2 hws)
  rw [mul_div_assoc', mul_div_mul_left _ _ this]

theorem analyticOrderAt_curveL_ne_top' (s : ℂ) : analyticOrderAt (RH.DensityFunctional.curveL E) s ≠ ⊤ :=
  RH.TailsLandau.analyticOrderAt_ne_top_of_entire (RH.DensityFunctional.isLFunction_curveL E).1
    (z₀ := 3) (curveL_ne_zero E (by norm_num) (by norm_num)) s

/-- **The poles are on `Re s = 1`.** Every zero of `L(E, s)` right of `0`, other than `s = 1`, is on `Re s = 1`, the numerator
`ζ(s) ζ(s − 1)` does not vanish there, and `curveZeta E` has a pole there of exactly the order of the zero of `L(E, s)`. -/
theorem poles_on_line {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (h0 : RH.DensityFunctional.curveL E s = 0) :
    s.re = 1 ∧ riemannZeta s * riemannZeta (s - 1) ≠ 0 ∧ 0 < analyticOrderNatAt (RH.DensityFunctional.curveL E) s ∧
      ∃ c ≠ 0, Tendsto (fun w => (w - s) ^ analyticOrderNatAt (RH.DensityFunctional.curveL E) s * curveZeta E w)
        (𝓝[≠] s) (𝓝 c) := by
  have hre := RH.DensityFunctional.curveL_zero_re_eq_one E hs h0
  have hz1 : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre.ge
  have hz2 : riemannZeta (s - 1) ≠ 0 := fun h => by
    have := zeta_sub_one_zero_re hs h
    linarith
  have hN : riemannZeta s * riemannZeta (s - 1) ≠ 0 := mul_ne_zero hz1 hz2
  have hs2 : s - 1 ≠ 1 := by
    intro h
    have := congrArg Complex.re h
    rw [Complex.sub_re, Complex.one_re] at this
    linarith
  have hcont : ContinuousAt (fun w => riemannZeta w * riemannZeta (w - 1)) s :=
    ((differentiableAt_riemannZeta hs1).mul
      ((differentiableAt_riemannZeta hs2).comp s (differentiableAt_id.sub_const 1))).continuousAt
  have hLa : AnalyticAt ℂ (RH.DensityFunctional.curveL E) s :=
    (RH.DensityFunctional.isLFunction_curveL E).1.analyticAt s
  have hfin := analyticOrderAt_curveL_ne_top' E s
  refine ⟨hre, hN, ?_, tendsto_mul_pow_div hcont hN hLa hfin⟩
  rw [Nat.pos_iff_ne_zero]
  intro hm
  have h0' : analyticOrderAt (RH.DensityFunctional.curveL E) s = 0 := by
    rw [← Nat.cast_analyticOrderNatAt hfin, hm, Nat.cast_zero]
  rcases analyticOrderAt_eq_zero.1 h0' with h | h
  · exact h hLa
  · exact h h0

/-- **At `s = 1` the pole has order `rank E(ℚ) + 1`**: `ζ(s)` gives one, and `L(E, s)` vanishes to the order of the rank. -/
theorem pole_one : ∃ c ≠ 0, Tendsto (fun w => (w - 1) ^ (Module.finrank ℤ E.toAffine.Point + 1) * curveZeta E w)
    (𝓝[≠] 1) (𝓝 c) := by
  have hLa : AnalyticAt ℂ (RH.DensityFunctional.curveL E) 1 :=
    (RH.DensityFunctional.isLFunction_curveL E).1.analyticAt 1
  have hfin := RH.DensityFunctional.analyticOrderAt_curveL_ne_top E
  obtain ⟨g, hg, hg1, hev⟩ := hLa.analyticOrderAt_eq_natCast.1 (Nat.cast_analyticOrderNatAt hfin).symm
  rw [RH.DensityFunctional.order_curveL_eq_finrank E] at hev
  set r := Module.finrank ℤ E.toAffine.Point
  refine ⟨1 * (riemannZeta (1 - 1) / g 1),
    by rw [one_mul, sub_self, riemannZeta_zero]; exact div_ne_zero (by norm_num) hg1, ?_⟩
  have hz0 : ContinuousAt (fun w => riemannZeta (w - 1)) 1 := by
    have hd : DifferentiableAt ℂ (fun w : ℂ => w - 1) 1 := differentiableAt_id.sub_const 1
    have hz : DifferentiableAt ℂ riemannZeta ((fun w : ℂ => w - 1) 1) :=
      differentiableAt_riemannZeta (by norm_num)
    exact (DifferentiableAt.comp (f := fun w : ℂ => w - 1) (1 : ℂ) hz hd).continuousAt
  have hlim2 : Tendsto (fun w => riemannZeta (w - 1) / g w) (𝓝[≠] 1) (𝓝 (riemannZeta (1 - 1) / g 1)) :=
    (hz0.div hg.continuousAt hg1).tendsto.mono_left nhdsWithin_le_nhds
  refine (riemannZeta_residue_one.mul hlim2).congr' ?_
  have hgne : ∀ᶠ w in 𝓝[≠] (1 : ℂ), g w ≠ 0 := nhdsWithin_le_nhds (hg.continuousAt.eventually_ne hg1)
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin, hgne] with w hw hw1 hgw
  have hw1' : w - 1 ≠ 0 := sub_ne_zero.2 hw1
  rw [curveZeta, hw, smul_eq_mul]
  field_simp
  ring

/-- **At `s = 2` a simple pole**, from `ζ(s − 1)`: `(s − 2) curveZeta E s → ζ(2) / L(E, 2) ≠ 0`. -/
theorem pole_two : ∃ c ≠ 0, Tendsto (fun w => (w - 2) * curveZeta E w) (𝓝[≠] 2) (𝓝 c) := by
  have hL2 : RH.DensityFunctional.curveL E 2 ≠ 0 := curveL_ne_zero E (by norm_num) (by norm_num)
  have hz2 : riemannZeta 2 ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by norm_num)
  refine ⟨riemannZeta 2 * 1 / RH.DensityFunctional.curveL E 2, by simp [hz2, hL2], ?_⟩
  have hshift : Tendsto (fun w : ℂ => w - 1) (𝓝[≠] 2) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun w : ℂ => w - 1) (𝓝 2) (𝓝 (2 - 1)) := tendsto_id.sub tendsto_const_nhds
      norm_num at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      intro h
      apply hw
      have h' : w - 1 = 1 := Set.mem_singleton_iff.1 h
      exact Set.mem_singleton_iff.2 (by linear_combination h')
  have hres : Tendsto (fun w : ℂ => (w - 2) * riemannZeta (w - 1)) (𝓝[≠] 2) (𝓝 1) := by
    have := riemannZeta_residue_one.comp hshift
    refine this.congr' (Eventually.of_forall fun w => ?_)
    simp only [Function.comp]
    ring_nf
  have hz : Tendsto riemannZeta (𝓝[≠] 2) (𝓝 (riemannZeta 2)) :=
    ((differentiableAt_riemannZeta (by norm_num : (2 : ℂ) ≠ 1)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hL : Tendsto (RH.DensityFunctional.curveL E) (𝓝[≠] 2) (𝓝 (RH.DensityFunctional.curveL E 2)) :=
    (((RH.DensityFunctional.isLFunction_curveL E).1 2).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  refine ((hz.mul hres).div hL hL2).congr' (Eventually.of_forall fun w => ?_)
  rw [Pi.div_apply]
  simp only [curveZeta]
  ring

end RH.CurveZeta

#print axioms RH.CurveZeta.count_eq
#print axioms RH.CurveZeta.localZeta_eq
#print axioms RH.CurveZeta.hasProd_zetaFactor
#print axioms RH.CurveZeta.zeros_on_lines
#print axioms RH.CurveZeta.poles_on_line
#print axioms RH.CurveZeta.pole_one
#print axioms RH.CurveZeta.pole_two
