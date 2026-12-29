import Vendor.Whole.Dec28.DensityFabric.CriticalLine
import Vendor.Whole.Dec24.DensityFunctional.WeakBSDProof

/-!
# The product of the densities over all the primes, at the line

Tom, 2026-12-28: "do the product over all primes at the line... holy shit".

The product `∏_p ρ_p` converges only for `σ > 1`, so "at the line" has two readings, and both are here.

**At the centre of the wave's `L`-function, `σ = ½`.** The density of a prime at the angle `0` is `ρ_p(0) = P_{p^{−σ}}(θ_p)`;
for `σ > 1` the product of all of them is the Euler product divided by `ζ(2σ)` (`RH.PrimeLayer.poisson_of` for a wave). With a
presentation `L(σ + ½) = G(σ + ½) · (Euler product)` (`RH.DensityFunctional.Presentation`), the product continues to
`densityL L G u = L(u)/(G(u) ζ(2u − 1))`, `u = σ + ½`.
* `zetaShift u = ζ(2u − 1)`; **`zetaShift_order`**: it is meromorphic at `u = 1` of order `−1` (Mathlib's
  `riemannZeta_residue_one` and the removable singularity theorem); `meromorphic_zetaShift`: meromorphic on the plane.
* **`order_eq_of_eq_on_ray`**: two meromorphic functions on the plane that agree at the real points `σ + ½`, `σ > 1`, have the same
  order at `1`. So the order of the continued product does not depend on the continuation.
* `densityProduct c σ = ∏'_p P_{p^{−σ}}(arccos(c_p/2))`; **`hasProd_density`**: for tempered `c` and `σ > 1` the product converges
  to `exp(logL c σ)/ζ(2σ)`.
* **`densityL_hasProd`**: for a presentation, `densityL L G (σ + ½)` is that product, `σ > 1`.
* **`densityL_order`**: if `L` has order `n` at the centre, `densityL L G` has order `n + 1` there.
* **`curve_density_product`**: for every elliptic curve over `ℚ`, with no hypothesis, the product over all the primes of its
  densities at the angle `0` continues meromorphically to the plane, and every such continuation **vanishes at the centre to
  order exactly `rank E(ℚ) + 1`**. The densities are the curve's: at all but finitely many primes `√p · c_p` is the integer `a_p`
  with local factor `1 − a_p p^{−s} + p · p^{−2s}` (the clause of `exists_presentation`, carried in the statement).
* **`rank_density_curve_frobenius`**: `rank_density_curve_unconditional` with the same clause carried: the rank is minus the residue
  of the excess of the curve's own densities.
* **`wave_density_product`**: for an odd Hecke wave inside the light cone at every prime, the order is `waveRank ψ + 1 ≥ 2`.

**At the line where each density is a point mass, `σ → 0`.** There the product has no value: each factor `ρ_p(0)` tends to `0` or
to `∞`. What has a limit is the product of the densities as a joint law of the angles:
* **`density_product_tendsto_delta`**: for every finite set of primes and continuous periodic `f_p`, `∏_p ∫ f_p ρ_p → ∏_p 2π f_p(θ_p)`:
  the joint law tends to the point mass at the wave's Satake angles, a single point of the torus of all the primes. By
  `RH.DensityFunctional.hohenberg_kohn` that point determines the wave.

**What it teaches.** The density functional of the Hohenberg–Kohn page, `∏_p ρ_p(0)`, is a function of `σ` that reaches the centre
only by continuation, and there it vanishes, for every elliptic curve, to one more than the rank. The one is the pole of `ζ(2σ)` at
`σ = ½`, the squares of the primes; the rest is the Mordell–Weil rank, by the rank statement of Birch and Swinnerton-Dyer proved in
the tree. A curve of rank `0` has a simple zero there; rank `r` a zero of order `r + 1`. At the other line the same product,
read as a law on the angles, collapses onto the one point that is the wave.

**Triviality check.** `densityL_order` is the arithmetic of meromorphic orders, `n − (0 + (−1))`; the content is the order `−1` of
`ζ(2u − 1)` (`zetaShift_order`) and, for the curves, `order_curveL_eq_finrank` (OpenAI's weak BSD in the tree). `hasProd_density`
is `poisson_of` for any tempered `c`. `density_product_tendsto_delta` is `density_tendsto_delta` prime by prime: its content is the
one-prime limit of `CriticalLine.lean`. Not here: weak convergence on the infinite torus against every continuous function (only
products of one-prime test functions).
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Real Filter Topology Set Function
open RH.Hammer.WeilCohnElkies (poissonK)
open RH.DensityFunctional (density angle Presentation logL)

/-! ## 1. `ζ(2u − 1)` has a simple pole at the centre -/

/-- `ζ(2u − 1)`: the factor `ζ(2σ)` at `u = σ + ½`. -/
def zetaShift (u : ℂ) : ℂ := riemannZeta (2 * u - 1)

/-- **`ζ(2u − 1)` has a simple pole at `u = 1`.** -/
theorem zetaShift_order : MeromorphicAt zetaShift 1 ∧ meromorphicOrderAt zetaShift 1 = ((-1 : ℤ) : WithTop ℤ) := by
  set g : ℂ → ℂ := update (fun u => (u - 1) * riemannZeta (2 * u - 1)) 1 (1 / 2) with hgdef
  have hlin : Continuous fun u : ℂ => 2 * u - 1 := by fun_prop
  have hmap : Tendsto (fun u : ℂ => 2 * u - 1) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu => fun h => hu ?_⟩
    · convert (hlin.tendsto 1).mono_left nhdsWithin_le_nhds using 2
      norm_num
    · have h' : 2 * u - 1 = 1 := h
      show u = 1
      linear_combination h' / 2
  have hlim : Tendsto (fun u : ℂ => (u - 1) * riemannZeta (2 * u - 1)) (𝓝[≠] 1) (𝓝 (1 / 2)) := by
    have h := (riemannZeta_residue_one.comp hmap).const_mul (1 / 2 : ℂ)
    rw [mul_one] at h
    refine h.congr fun u => ?_
    simp only [comp_apply]
    ring
  have hcont : ContinuousAt g 1 := continuousAt_update_same.2 hlim
  have hdiff : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ g z := eventually_nhdsWithin_of_forall fun z hz => by
    have hz' : z ≠ 1 := hz
    have h2 : 2 * z - 1 ≠ 1 := fun h => hz' (by linear_combination h / 2)
    have e : g =ᶠ[𝓝 z] fun u => (u - 1) * riemannZeta (2 * u - 1) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      exact update_of_ne hw _ _
    have hl' : DifferentiableAt ℂ (fun u : ℂ => 2 * u - 1) z := by fun_prop
    refine DifferentiableAt.congr_of_eventuallyEq ?_ e
    exact (differentiableAt_id.sub_const 1).mul ((differentiableAt_riemannZeta h2).comp z hl')
  have han : AnalyticAt ℂ g 1 := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff hcont
  have hg1 : g 1 = 1 / 2 := by simp [hgdef]
  have hrep : ∀ᶠ z in 𝓝[≠] (1 : ℂ), zetaShift z = (z - 1) ^ (-1 : ℤ) • g z := eventually_nhdsWithin_of_forall fun z hz => by
    have hz' : z ≠ 1 := hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 hz'
    rw [hgdef, update_of_ne hz', smul_eq_mul, zpow_neg, zpow_one, zetaShift]
    field_simp
  have hm1 : MeromorphicAt (fun z : ℂ => (z - 1) ^ (-1 : ℤ) • g z) 1 :=
    (((MeromorphicAt.id 1).sub (MeromorphicAt.const 1 1)).zpow (-1)).smul han.meromorphicAt
  have hZm : MeromorphicAt zetaShift 1 := hm1.congr (hrep.mono fun z hz => hz.symm)
  refine ⟨hZm, (meromorphicOrderAt_eq_int_iff hZm).2 ⟨g, han, ?_, hrep⟩⟩
  rw [hg1]
  norm_num

theorem differentiableAt_zetaShift {z : ℂ} (hz : z ≠ 1) : DifferentiableAt ℂ zetaShift z := by
  have h2 : 2 * z - 1 ≠ 1 := fun h => hz (by linear_combination h / 2)
  have hl' : DifferentiableAt ℂ (fun u : ℂ => 2 * u - 1) z := by fun_prop
  exact (differentiableAt_riemannZeta h2).comp z hl'

/-- `ζ(2u − 1)` is meromorphic on the plane. -/
theorem meromorphic_zetaShift : Meromorphic zetaShift := by
  intro u
  by_cases hu : u = 1
  · rw [hu]
    exact zetaShift_order.1
  · have hd : DifferentiableOn ℂ zetaShift ({1}ᶜ : Set ℂ) := fun z hz => (differentiableAt_zetaShift hz).differentiableWithinAt
    exact (hd.analyticAt (isOpen_compl_singleton.mem_nhds hu)).meromorphicAt

/-- **The order at the centre does not depend on the continuation**: two meromorphic functions on the plane that agree at the real
points `σ + ½`, `σ > 1`, have the same order at `1`. -/
theorem order_eq_of_eq_on_ray {D D' : ℂ → ℂ} (hD : Meromorphic D) (hD' : Meromorphic D')
    (h : ∀ σ : ℝ, 1 < σ → D ((σ + 1 / 2 : ℝ) : ℂ) = D' ((σ + 1 / 2 : ℝ) : ℂ)) :
    meromorphicOrderAt D' 1 = meromorphicOrderAt D 1 := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hz2 : Tendsto (fun n : ℕ => (((3 / 2 + 1 / ((n : ℝ) + 1)) + 1 / 2 : ℝ) : ℂ)) atTop (𝓝[≠] (2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h1 : Tendsto (fun n : ℕ => (3 / 2 + 1 / ((n : ℝ) + 1)) + 1 / 2) atTop (𝓝 ((3 / 2 + 0) + 1 / 2)) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat).const_add (3 / 2)).add_const (1 / 2)
      have h2 := (Complex.continuous_ofReal.tendsto _).comp h1
      have e : ((3 / 2 + 0 + 1 / 2 : ℝ) : ℂ) = 2 := by
        rw [show (3 / 2 + 0 + 1 / 2 : ℝ) = 2 by norm_num, Complex.ofReal_ofNat]
      rw [e] at h2
      exact h2
    · intro hn
      have h' : ((((3 / 2 + 1 / ((n : ℝ) + 1)) + 1 / 2 : ℝ) : ℂ)) = ((2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_ofNat]; exact hn
      have h'' := Complex.ofReal_injective h'
      linarith [hpos n]
  have hfreq : ∃ᶠ w in 𝓝[≠] (2 : ℂ), D w = D' w :=
    hz2.frequently (Eventually.frequently (Eventually.of_forall fun n => h _ (by linarith [hpos n])))
  have hev : D =ᶠ[𝓝[≠] (2 : ℂ)] D' := ((hD 2).frequently_eq_iff_eventuallyEq (hD' 2)).1 hfreq
  have htop2 : meromorphicOrderAt (D - D') 2 = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    exact hev.mono fun w hw => by simp [hw]
  have hMon : MeromorphicOn (D - D') Set.univ := fun x _ => (hD x).sub (hD' x)
  have htop1 : meromorphicOrderAt (D - D') 1 = ⊤ := by
    by_contra hne
    exact hMon.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (mem_univ 1) (mem_univ 2) hne htop2
  have hev1 : D =ᶠ[𝓝[≠] (1 : ℂ)] D' := by
    have := meromorphicOrderAt_eq_top_iff.1 htop1
    exact this.mono fun w hw => by simpa [sub_eq_zero] using hw
  exact (meromorphicOrderAt_congr hev1).symm

/-! ## 2. The product of the densities -/

/-- **The product over all the primes of the densities at the angle `0`**, for tempered coefficients: `∏_p P_{p^{−σ}}(θ_p)`,
`2 cos θ_p = c_p`. -/
def densityProduct (c : Nat.Primes → ℝ) (σ : ℝ) : ℝ := ∏' p : Nat.Primes, poissonK (((p : ℕ) : ℝ) ^ (-σ)) (arccos (c p / 2))

/-- **The product converges for `σ > 1`, to the Euler product over `ζ(2σ)`.** -/
theorem hasProd_density {c : Nat.Primes → ℝ} (hc : ∀ p, |c p| ≤ 2) {σ : ℝ} (hσ : 1 < σ) :
    HasProd (fun p : Nat.Primes => ((poissonK (((p : ℕ) : ℝ) ^ (-σ)) (arccos (c p / 2)) : ℝ) : ℂ))
      (Complex.exp ((logL c σ : ℝ) : ℂ) / riemannZeta (2 * σ)) := by
  have hprod := RH.DensityFunctional.hasProd_tempered hc hσ
  have h2σ : 1 < ((2 * σ : ℝ) : ℂ).re := by simp; linarith
  have hz := riemannZeta_eulerProduct_hasProd h2σ
  have hz0 : riemannZeta ((2 * σ : ℝ) : ℂ) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h2σ.le
  have hm := hprod.mul (hz.inv₀ hz0)
  rw [div_eq_mul_inv, show (2 : ℂ) * (σ : ℂ) = ((2 * σ : ℝ) : ℂ) by push_cast; ring]
  refine hm.congr_fun fun p => ?_
  set x : ℝ := ((p : ℕ) : ℝ) ^ (-σ) with hxdef
  have hx0 : 0 ≤ x := rpow_nonneg (Nat.cast_nonneg _) _
  have hx1 : x < 1 := rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.2.one_lt) (by linarith)
  have hcos : 2 * cos (arccos (c p / 2)) = c p := by
    obtain ⟨a1, a2⟩ := abs_le.1 (hc p)
    rw [cos_arccos (by linarith) (by linarith)]; ring
  have hd := RH.PrimeLayer.den_pos (hc p) hx0 hx1
  have hxc : ((p : ℕ) : ℂ) ^ (-(σ : ℂ)) = ((x : ℝ) : ℂ) := by
    rw [hxdef, Complex.ofReal_cpow (Nat.cast_nonneg _)]; push_cast; rfl
  have hx2 : ((p : ℕ) : ℂ) ^ (-(((2 * σ : ℝ)) : ℂ)) = ((x ^ 2 : ℝ) : ℂ) := by
    rw [hxdef, ← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _), Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast; ring_nf
  have hP : poissonK x (arccos (c p / 2)) = (1 - c p * x + x ^ 2)⁻¹ * (1 - x ^ 2) := by
    unfold poissonK
    rw [show 1 - 2 * x * cos (arccos (c p / 2)) + x ^ 2 = 1 - c p * x + x ^ 2 by
      rw [show 2 * x * cos (arccos (c p / 2)) = x * (2 * cos (arccos (c p / 2))) by ring, hcos]; ring]
    field_simp
  rw [hxc, hx2, inv_inv, hP]
  push_cast; ring

/-- The continuation of the product of the densities: `L(u)/(G(u) ζ(2u − 1))`, `u = σ + ½`. -/
def densityL (L G : ℂ → ℂ) : ℂ → ℂ := L / (G * zetaShift)

theorem meromorphic_densityL {L G : ℂ → ℂ} (hL : Meromorphic L) (hG : Meromorphic G) : Meromorphic (densityL L G) :=
  fun x => (hL x).div ((hG x).mul (meromorphic_zetaShift x))

/-- **For a presentation, `densityL` is the product of the densities**, at `u = σ + ½`, `σ > 1`. -/
theorem densityL_hasProd {L G : ℂ → ℂ} {c : Nat.Primes → ℝ} (hP : Presentation L c G) {σ : ℝ} (hσ : 1 < σ) :
    HasProd (fun p : Nat.Primes => ((poissonK (((p : ℕ) : ℝ) ^ (-σ)) (arccos (c p / 2)) : ℝ) : ℂ))
      (densityL L G ((σ + 1 / 2 : ℝ) : ℂ)) := by
  have e : densityL L G ((σ + 1 / 2 : ℝ) : ℂ) = Complex.exp ((logL c σ : ℝ) : ℂ) / riemannZeta (2 * σ) := by
    simp only [densityL, Pi.div_apply, Pi.mul_apply, zetaShift]
    rw [hP.eq σ hσ, show 2 * ((σ + 1 / 2 : ℝ) : ℂ) - 1 = 2 * (σ : ℂ) by push_cast; ring,
      mul_div_mul_left _ _ (hP.ne σ hσ)]
  rw [e]
  exact hasProd_density hP.tempered hσ

/-- **The order of the product at the centre is one more than the order of `L`.** -/
theorem densityL_order {L G : ℂ → ℂ} {c : Nat.Primes → ℝ} (hP : Presentation L c G) (hL : MeromorphicAt L 1) {n : ℤ}
    (hn : meromorphicOrderAt L 1 = n) :
    MeromorphicAt (densityL L G) 1 ∧ meromorphicOrderAt (densityL L G) 1 = ((n + 1 : ℤ) : WithTop ℤ) := by
  obtain ⟨hZm, hZo⟩ := zetaShift_order
  have hGm : MeromorphicAt G 1 := hP.centre.meromorphicAt
  have hGo : meromorphicOrderAt G 1 = ((0 : ℤ) : WithTop ℤ) :=
    (meromorphicOrderAt_eq_int_iff hGm).2 ⟨G, hP.centre, hP.centre_ne, Eventually.of_forall fun z => by simp⟩
  refine ⟨hL.div (hGm.mul hZm), ?_⟩
  rw [densityL, meromorphicOrderAt_div hL (hGm.mul hZm), meromorphicOrderAt_mul hGm hZm, hn, hGo, hZo,
    show n + 1 = n - (0 + -1) by ring]
  norm_cast

/-- **The product of an elliptic curve's densities over all the primes vanishes at the centre to order `rank + 1`**, with no
hypothesis. There are tempered coefficients `c` (`2 cos θ_p` at all but finitely many primes) and a factor `G` such that the product
of the densities at the angle `0` converges for `σ > 1` to `densityL (curveL E) G (σ + ½)`, a meromorphic function on the plane
of order `rank E(ℚ) + 1` at the centre `1`; and every meromorphic function on the plane that is that product for `σ > 1` has the same
order there. -/
theorem curve_density_product (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (c : Nat.Primes → ℝ) (G : ℂ → ℂ), (∀ p, |c p| ≤ 2) ∧
      (∀ᶠ p : Nat.Primes in Filter.cofinite, ∃ a : ℤ, √((p : ℕ) : ℝ) * c p = a ∧
        ∀ s : ℂ, OAI.NumberTheory.RankCircuits.HW.den E p s =
          1 - (a : ℂ) * OAI.NumberTheory.RankCircuits.HW.basePow p s +
            ((p : ℕ) : ℂ) * OAI.NumberTheory.RankCircuits.HW.basePow p s ^ 2) ∧
      (∀ σ : ℝ, 1 < σ → HasProd (fun p : Nat.Primes => ((poissonK (((p : ℕ) : ℝ) ^ (-σ)) (arccos (c p / 2)) : ℝ) : ℂ))
        (densityL (RH.DensityFunctional.curveL E) G ((σ + 1 / 2 : ℝ) : ℂ))) ∧
      Meromorphic (densityL (RH.DensityFunctional.curveL E) G) ∧
      meromorphicOrderAt (densityL (RH.DensityFunctional.curveL E) G) 1 =
        ((((Module.finrank ℤ E.toAffine.Point : ℕ) : ℤ) + 1 : ℤ) : WithTop ℤ) ∧
      ∀ D : ℂ → ℂ, Meromorphic D →
        (∀ σ : ℝ, 1 < σ → HasProd (fun p : Nat.Primes => ((poissonK (((p : ℕ) : ℝ) ^ (-σ)) (arccos (c p / 2)) : ℝ) : ℂ))
          (D ((σ + 1 / 2 : ℝ) : ℂ))) →
        meromorphicOrderAt D 1 = ((((Module.finrank ℤ E.toAffine.Point : ℕ) : ℤ) + 1 : ℤ) : WithTop ℤ) := by
  obtain ⟨c, G, hP, hfrob⟩ := RH.DensityFunctional.exists_presentation E (RH.DensityFunctional.isLFunction_curveL E)
  have hent := (RH.DensityFunctional.isLFunction_curveL E).1
  have han : AnalyticAt ℂ (RH.DensityFunctional.curveL E) 1 := hent.analyticAt 1
  have hfin := RH.DensityFunctional.analyticOrderAt_curveL_ne_top E
  have hcast : analyticOrderAt (RH.DensityFunctional.curveL E) 1 =
      ((Module.finrank ℤ E.toAffine.Point : ℕ) : ℕ∞) := by
    rw [← RH.DensityFunctional.order_curveL_eq_finrank E]
    exact (Nat.cast_analyticOrderNatAt hfin).symm
  have hn : meromorphicOrderAt (RH.DensityFunctional.curveL E) 1 = (((Module.finrank ℤ E.toAffine.Point : ℕ) : ℤ) : WithTop ℤ) := by
    rw [han.meromorphicOrderAt_eq, hcast]
    rfl
  obtain ⟨-, ho⟩ := densityL_order hP han.meromorphicAt hn
  have hdm : Meromorphic (densityL (RH.DensityFunctional.curveL E) G) :=
    meromorphic_densityL (fun x => (hent.analyticAt x).meromorphicAt) hP.mero
  refine ⟨c, G, hP.tempered, hfrob, fun σ hσ => densityL_hasProd hP hσ, hdm, ho, fun D hD hprod => ?_⟩
  rw [order_eq_of_eq_on_ray hdm hD fun σ hσ => (densityL_hasProd hP hσ).unique (hprod σ hσ), ho]

/-- **The rank is minus the residue of the excess of the curve's own densities**, with no hypothesis: there are tempered `c` with
`√p · c_p` the integer `a_p` of the curve's local factor `1 − a_p p^{−s} + p · p^{−2s}` at all but finitely many primes, whose excess
has a continuation, and every continuation `E'` has `(s − 1) E'(s) → −rank E(ℚ)`. -/
theorem rank_density_curve_frobenius (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ c : Nat.Primes → ℝ, (∀ p, |c p| ≤ 2) ∧
      (∀ᶠ p : Nat.Primes in Filter.cofinite, ∃ a : ℤ, √((p : ℕ) : ℝ) * c p = a ∧
        ∀ s : ℂ, OAI.NumberTheory.RankCircuits.HW.den E p s =
          1 - (a : ℂ) * OAI.NumberTheory.RankCircuits.HW.basePow p s +
            ((p : ℕ) : ℂ) * OAI.NumberTheory.RankCircuits.HW.basePow p s ^ 2) ∧
      (∃ E' : ℂ → ℂ, RH.DensityFunctional.Continues c 1 (1 / 2) E') ∧
      ∀ E' : ℂ → ℂ, RH.DensityFunctional.Continues c 1 (1 / 2) E' →
        Tendsto (fun s => (s - 1) * E' s) (𝓝[≠] 1) (𝓝 (-((Module.finrank ℤ E.toAffine.Point : ℕ) : ℂ))) := by
  obtain ⟨c, G, hP, hfrob⟩ := RH.DensityFunctional.exists_presentation E (RH.DensityFunctional.isLFunction_curveL E)
  obtain ⟨hE, hlim⟩ := hP.residue_entire (RH.DensityFunctional.isLFunction_curveL E).1
  rw [RH.DensityFunctional.order_curveL_eq_finrank E] at hlim
  exact ⟨c, hP.tempered, hfrob, ⟨_, hE⟩, hlim⟩

section Wave

open RH.BilliardBound RH.GravityLaw.WaveRamanujan RH.DensityFunctional

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- **The product of a wave's densities vanishes at the centre to order `waveRank ψ + 1 ≥ 2`**, inside the light cone at every
prime, for every meromorphic continuation of the product. -/
theorem wave_density_product (h : HeckeWave ψ s lam) (hcone : ∀ p : ℕ, p.Prime → (lam p).re ^ 2 ≤ 4 * p) :
    ∃ G : ℂ → ℂ, (∀ σ : ℝ, 1 < σ → HasProd (fun p : Nat.Primes =>
        ((poissonK (((p : ℕ) : ℝ) ^ (-σ)) (arccos (waveCoeff lam p / 2)) : ℝ) : ℂ)) (densityL (mellin (gx ψ)) G ((σ + 1 / 2 : ℝ) : ℂ))) ∧
      Meromorphic (densityL (mellin (gx ψ)) G) ∧
      meromorphicOrderAt (densityL (mellin (gx ψ)) G) 1 = ((((waveRank ψ : ℕ) : ℤ) + 1 : ℤ) : WithTop ℤ) ∧ 2 ≤ waveRank ψ + 1 ∧
      ∀ D : ℂ → ℂ, Meromorphic D →
        (∀ σ : ℝ, 1 < σ → HasProd (fun p : Nat.Primes =>
          ((poissonK (((p : ℕ) : ℝ) ^ (-σ)) (arccos (waveCoeff lam p / 2)) : ℝ) : ℂ)) (D ((σ + 1 / 2 : ℝ) : ℂ))) →
        meromorphicOrderAt D 1 = ((((waveRank ψ : ℕ) : ℤ) + 1 : ℤ) : WithTop ℤ) := by
  obtain ⟨C₁, -, hP⟩ := wave_presentation h hcone
  obtain ⟨hn, h1⟩ := waveRank_spec h
  have hent : Differentiable ℂ (mellin (gx ψ)) := (wave_L_inputs h).1
  have hm : MeromorphicAt (mellin (gx ψ)) 1 := (hent.analyticAt 1).meromorphicAt
  obtain ⟨-, hdo⟩ := densityL_order hP hm hn
  have hdm : Meromorphic (densityL (mellin (gx ψ)) (waveG C₁ (s - 1 / 2))) :=
    meromorphic_densityL (fun x => (hent.analyticAt x).meromorphicAt) hP.mero
  refine ⟨waveG C₁ (s - 1 / 2), fun σ hσ => densityL_hasProd hP hσ, hdm, hdo, by omega, fun D hD hprod => ?_⟩
  rw [order_eq_of_eq_on_ray hdm hD fun σ hσ => (densityL_hasProd hP hσ).unique (hprod σ hσ), hdo]

end Wave

/-! ## 3. At the line where each density is a point mass -/

/-- **The joint law of the angles tends to the point mass at the Satake angles**: for every finite set of primes and continuous
`2π`-periodic `f_p`, `∏_{p ∈ S} ∫₀^{2π} f_p ρ_p → ∏_{p ∈ S} 2π f_p(θ_p)` as `σ → 0⁺`. -/
theorem density_product_tendsto_delta (lam : ℕ → ℂ) (S : Finset Nat.Primes) {f : Nat.Primes → ℝ → ℝ}
    (hf : ∀ p, Continuous (f p)) (hper : ∀ p, Function.Periodic (f p) (2 * π)) :
    Tendsto (fun σ => ∏ p ∈ S, ∫ θ in (0 : ℝ)..2 * π, f p θ * density lam σ p θ) (𝓝[>] 0)
      (𝓝 (∏ p ∈ S, 2 * π * f p (angle lam p))) :=
  tendsto_finsetProd S fun p _ => density_tendsto_delta lam p.2 (hf p) (hper p)

end RH.DensityFabric
