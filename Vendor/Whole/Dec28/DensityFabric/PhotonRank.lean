import Vendor.Whole.Dec28.DensityFabric.PhotonCondensate
import Vendor.Whole.Dec28.DensityFabric.AllPrimes
import Vendor.Nov02.CascadeBridge

/-!
# The photon condensing is the `+1` of `rank + 1`

Tom, 2026-12-28: "tie the photon condensing to the rank + 1".

The product of an elliptic curve's densities over all the primes vanishes at the centre to order `rank + 1` (`curve_density_product`):
it is `L(E, s)/(G(s) ζ(2s − 1))`, and the `+1` is the simple pole of `ζ(2s − 1) = zetaShift s` at `s = 1` (`zetaShift_order`), which
is the neutral channel of all the primes (`PhotonCondensate.lean`). The photon carries `ζ` (`RH.CascadeBridge.photon_carries_zeta`):
its `L`-function is `ζ(s) ζ(s − 1)`, times `1 − q^{1−s}` at level `q`. Here `s` is Hartnoll and Yang's variable and the centre is `s = 1`.

* **`zeta_order_one`**, **`photonL_order`**: `photonL s = ζ(s) ζ(s − 1)` has a simple pole at `s = 1`, from `ζ(s)`; `ζ(s − 1)` is
  `ζ(0) = −½` there.
* **`photonL_order_eq_zetaShift`**, **`photonL_div_zetaShift_tendsto`**: the photon's pole and the neutral channel's are the same pole:
  equal orders, and `photonL/zetaShift → −1` at `s = 1`.
* **`plusFactor_order`**, **`plusChannel_order`**: at one prime `q` the photon's channel of charge `+1`, `(1 − q^{1−s})⁻¹`, the sum whose
  divergence at `s = 1` is `photon_condenses`, has a simple pole at `s = 1` as a function of the complex `s`.
* **`photonLevel_order`**: the photon at level `q`, `ζ(s) ζ(s − 1)(1 − q^{1−s})`, has order `0` at `s = 1`: removing one prime's channel of
  charge `+1` removes the pole. **`photon_carries_zeta_order`**: the tree's photon eigenvector at level `q` has that `L`-series.
* **`rank_plus_one_photon`**: for every elliptic curve over ℚ, the continuation of the product of its densities has
  `ord₁(∏ ρ_p(0)) + ord₁ L(photon) = ord₁ L(E) = rank`: the `+1` of `rank + 1` is minus the order of the photon's pole.
* **`rank_plus_one_local`**: the same with one prime's charge `+1` channel in place of the photon's `L`-function, at every prime `q`.
* **`neutral_condensate_order`**: the neutral condensate `1/ζ(2s − 1)` vanishes to order exactly `1` at `s = 1`.

**What it teaches.** The `+1` of `rank + 1` is the photon condensing. The product of the densities is `L(E, s)` times the neutral
condensate `1/ζ(2s − 1)`, and that condensate vanishes at `s = 1` to the order of the photon's pole: the neutral channel of all the primes
and the photon's `L`-function have the same simple pole there, with ratio `−1`, and so does the photon's channel of charge `+1` at any single
prime, the divergence of `photon_condenses`. The photon at level `q`, with that one channel removed, has no pole. So the extra zero of the
product of the densities at the centre is one prime's worth of photon condensation, and the rank is what is left: `rank = ord₁ ∏ρ_p(0) +
ord₁ L(photon)`.

**What is not trivial and what is.** `zeta_order_one` and `photonL_order` copy the argument of `zetaShift_order` (the residue of `ζ`
at `1`); `photonL_div_zetaShift_tendsto` is three limits; `plusFactor_order` is Mathlib's order-one criterion with the derivative `log q`;
the rank statements are `curve_density_product` with these orders substituted. The ratio `−1` and the cancellation at level `q` are exact.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DensityFabric

open Filter Topology Function

/-! ## 1. The photon's `L`-function at `s = 1` -/

/-- **The photon's `L`-function** `ζ(s) ζ(s − 1)` (`photon_carries_zeta` at level one). -/
def photonL (s : ℂ) : ℂ := riemannZeta s * riemannZeta (s - 1)

/-- **`ζ` has a simple pole at `1`.** -/
theorem zeta_order_one : MeromorphicAt riemannZeta 1 ∧ meromorphicOrderAt riemannZeta 1 = ((-1 : ℤ) : WithTop ℤ) := by
  set g : ℂ → ℂ := update (fun u => (u - 1) * riemannZeta u) 1 1 with hgdef
  have hcont : ContinuousAt g 1 := continuousAt_update_same.2 riemannZeta_residue_one
  have hdiff : ∀ᶠ z in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ g z := eventually_nhdsWithin_of_forall fun z hz => by
    have hz' : z ≠ 1 := hz
    have e : g =ᶠ[𝓝 z] fun u => (u - 1) * riemannZeta u := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hz] with w hw
      exact update_of_ne hw _ _
    exact DifferentiableAt.congr_of_eventuallyEq ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz')) e
  have han : AnalyticAt ℂ g 1 := Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hdiff hcont
  have hg1 : g 1 = 1 := by simp [hgdef]
  have hrep : ∀ᶠ z in 𝓝[≠] (1 : ℂ), riemannZeta z = (z - 1) ^ (-1 : ℤ) • g z := eventually_nhdsWithin_of_forall fun z hz => by
    have hz' : z ≠ 1 := hz
    have hz1 : z - 1 ≠ 0 := sub_ne_zero.2 hz'
    rw [hgdef, update_of_ne hz', smul_eq_mul, zpow_neg, zpow_one]
    field_simp
  have hm1 : MeromorphicAt (fun z : ℂ => (z - 1) ^ (-1 : ℤ) • g z) 1 :=
    (((MeromorphicAt.id 1).sub (MeromorphicAt.const 1 1)).zpow (-1)).smul han.meromorphicAt
  have hZm : MeromorphicAt riemannZeta 1 := hm1.congr (hrep.mono fun z hz => hz.symm)
  refine ⟨hZm, (meromorphicOrderAt_eq_int_iff hZm).2 ⟨g, han, ?_, hrep⟩⟩
  rw [hg1]; norm_num

theorem analyticAt_zeta_sub_one : AnalyticAt ℂ (fun s : ℂ => riemannZeta (s - 1)) 1 := by
  have h0 : AnalyticAt ℂ riemannZeta 0 :=
    DifferentiableOn.analyticAt (s := {1}ᶜ) (fun z hz => (differentiableAt_riemannZeta hz).differentiableWithinAt)
      (isOpen_compl_singleton.mem_nhds (by norm_num))
  have h1 : AnalyticAt ℂ (fun s : ℂ => s - 1) 1 := by fun_prop
  have := h0.comp_of_eq h1 (by norm_num)
  exact this

/-- **The photon's `L`-function has a simple pole at `s = 1`.** -/
theorem photonL_order : MeromorphicAt photonL 1 ∧ meromorphicOrderAt photonL 1 = ((-1 : ℤ) : WithTop ℤ) := by
  obtain ⟨hZm, hZo⟩ := zeta_order_one
  have han := analyticAt_zeta_sub_one
  have hval : riemannZeta ((1 : ℂ) - 1) ≠ 0 := by rw [sub_self, riemannZeta_zero]; norm_num
  have h0 : meromorphicOrderAt (fun s : ℂ => riemannZeta (s - 1)) 1 = ((0 : ℤ) : WithTop ℤ) :=
    (meromorphicOrderAt_eq_int_iff han.meromorphicAt).2
      ⟨fun s => riemannZeta (s - 1), han, hval, Eventually.of_forall fun z => by simp⟩
  have hm : MeromorphicAt photonL 1 := hZm.mul han.meromorphicAt
  refine ⟨hm, ?_⟩
  show meromorphicOrderAt (riemannZeta * fun s => riemannZeta (s - 1)) 1 = _
  rw [meromorphicOrderAt_mul hZm han.meromorphicAt, hZo, h0, ← WithTop.coe_add]
  norm_num

/-- **The photon's pole is the neutral channel's**: equal orders at `s = 1`. -/
theorem photonL_order_eq_zetaShift : meromorphicOrderAt photonL 1 = meromorphicOrderAt zetaShift 1 := by
  rw [photonL_order.2, zetaShift_order.2]

/-- **The ratio of the two poles is `−1`**: `ζ(s) ζ(s − 1)/ζ(2s − 1) → −1` as `s → 1`. -/
theorem photonL_div_zetaShift_tendsto : Tendsto (fun s => photonL s / zetaShift s) (𝓝[≠] 1) (𝓝 (-1)) := by
  have hlin : Continuous fun u : ℂ => 2 * u - 1 := by fun_prop
  have hmap : Tendsto (fun u : ℂ => 2 * u - 1) (𝓝[≠] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun u hu => fun h => hu ?_⟩
    · convert (hlin.tendsto 1).mono_left nhdsWithin_le_nhds using 2
      norm_num
    · have h' : 2 * u - 1 = 1 := h
      show u = 1
      linear_combination h' / 2
  have hS : Tendsto (fun u : ℂ => (u - 1) * riemannZeta (2 * u - 1)) (𝓝[≠] 1) (𝓝 (1 / 2)) := by
    have h := (riemannZeta_residue_one.comp hmap).const_mul (1 / 2 : ℂ)
    rw [mul_one] at h
    refine h.congr fun u => ?_
    simp only [comp_apply]
    ring
  have hZ1 : Tendsto (fun u : ℂ => riemannZeta (u - 1)) (𝓝[≠] 1) (𝓝 (-1 / 2)) := by
    have h := analyticAt_zeta_sub_one.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
    simpa [riemannZeta_zero] using h
  have hnum := riemannZeta_residue_one.mul hZ1
  have hlim := hnum.div hS (by norm_num)
  rw [show (1 : ℂ) * (-1 / 2) / (1 / 2) = -1 by norm_num] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  simp only [Pi.div_apply, photonL, zetaShift]
  rw [mul_assoc, mul_div_mul_left _ _ hs1]

/-! ## 2. One prime's channel of charge `+1` -/

/-- The inverse of the photon's channel of charge `+1` at `q`: `1 − q^{1−s}`. -/
def plusFactor (q : ℝ) (s : ℂ) : ℂ := 1 - (q : ℂ) ^ (1 - s)

theorem plusFactor_eq {q : ℝ} (hq : 0 < q) (s : ℂ) :
    plusFactor q s = 1 - Complex.exp ((Real.log q : ℂ) * (1 - s)) := by
  unfold plusFactor
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), Complex.ofReal_log hq.le]

/-- **`1 − q^{1−s}` has a simple zero at `s = 1`**, with derivative `log q`. -/
theorem plusFactor_order {q : ℝ} (hq : 1 < q) :
    AnalyticAt ℂ (plusFactor q) 1 ∧ meromorphicOrderAt (plusFactor q) 1 = ((1 : ℤ) : WithTop ℤ) := by
  have hq0 : 0 < q := by linarith
  have hl : (Real.log q : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hq).ne'
  have e : plusFactor q = fun s => 1 - Complex.exp ((Real.log q : ℂ) * (1 - s)) := funext (plusFactor_eq hq0)
  have han : AnalyticAt ℂ (plusFactor q) 1 := by rw [e]; fun_prop
  have hd : HasDerivAt (plusFactor q) ((Real.log q : ℂ)) 1 := by
    rw [e]
    have h := ((((hasDerivAt_id' (1 : ℂ)).const_sub 1).const_mul (Real.log q : ℂ)).cexp).const_sub 1
    convert h using 1
    rw [sub_self, mul_zero, Complex.exp_zero]; ring
  have hz : plusFactor q 1 = 0 := by rw [plusFactor_eq hq0]; simp
  have ho := han.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz (by rw [hd.deriv]; exact hl)
  refine ⟨han, ?_⟩
  rw [han.meromorphicOrderAt_eq, ho]
  rfl

/-- **One prime's channel of charge `+1` has a simple pole at `s = 1`**: the divergence of `photon_condenses`, as a function of `s`. -/
theorem plusChannel_order {q : ℝ} (hq : 1 < q) :
    meromorphicOrderAt (fun s => (plusFactor q s)⁻¹) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  rw [show (fun s => (plusFactor q s)⁻¹) = (plusFactor q)⁻¹ from rfl, meromorphicOrderAt_inv, (plusFactor_order hq).2]
  rfl

/-- **The photon at level `q`**: `ζ(s) ζ(s − 1)(1 − q^{1−s})`. -/
def photonLevel (q : ℝ) (s : ℂ) : ℂ := photonL s * plusFactor q s

/-- **At level `q` the photon has no pole at `s = 1`**: one prime's channel of charge `+1` removed. -/
theorem photonLevel_order {q : ℝ} (hq : 1 < q) :
    MeromorphicAt (photonLevel q) 1 ∧ meromorphicOrderAt (photonLevel q) 1 = ((0 : ℤ) : WithTop ℤ) := by
  obtain ⟨hPm, hPo⟩ := photonL_order
  obtain ⟨hFa, hFo⟩ := plusFactor_order hq
  refine ⟨hPm.mul hFa.meromorphicAt, ?_⟩
  show meromorphicOrderAt (photonL * plusFactor q) 1 = _
  rw [meromorphicOrderAt_mul hPm hFa.meromorphicAt, hPo, hFo, ← WithTop.coe_add]
  norm_num

/-- **The tree's photon at level `q` has the `L`-series `photonLevel q`**, which has no pole at `s = 1`
(`RH.CascadeBridge.photon_carries_zeta_vendored`). -/
theorem photon_carries_zeta_order {M : Type*} [AddCommGroup M] [Module ℝ M] (T : ℕ → Module.End ℝ M) {q : ℕ}
    (hq : q.Prime) (v : M) (hv : v ≠ 0) (hT1 : T 1 = 1) (hmul : ∀ m n, Nat.Coprime m n → T (m * n) = T m * T n)
    (hrec : ∀ p k, p.Prime → p ≠ q → T (p ^ (k + 2)) = T p * T (p ^ (k + 1)) - (p : ℝ) • T (p ^ k))
    (hpow : ∀ k, T (q ^ k) = T q ^ k) (hp : ∀ p, p.Prime → p ≠ q → T p v = ((p : ℝ) + 1) • v)
    (hqv : T q v = v) (c : ℕ → ℝ) (hc : ∀ n, 0 < n → T n v = c n • v) :
    (∀ s : ℂ, 2 < s.re → LSeries (fun n => (c n : ℂ)) s = photonLevel q s) ∧
      meromorphicOrderAt (photonLevel q) 1 = ((0 : ℤ) : WithTop ℤ) := by
  refine ⟨fun s hs => ?_, (photonLevel_order (by exact_mod_cast hq.one_lt)).2⟩
  rw [(RH.CascadeBridge.photon_carries_zeta_vendored T hq v hv hT1 hmul hrec hpow hp hqv c hc hs).2]
  simp only [photonLevel, photonL, plusFactor]
  push_cast; ring

/-! ## 3. The `+1` of `rank + 1` -/

/-- **The neutral condensate `1/ζ(2s − 1)` vanishes to order exactly `1` at `s = 1`.** -/
theorem neutral_condensate_order : meromorphicOrderAt (fun s => (zetaShift s)⁻¹) 1 = ((1 : ℤ) : WithTop ℤ) := by
  rw [show (fun s => (zetaShift s)⁻¹) = zetaShift⁻¹ from rfl, meromorphicOrderAt_inv, zetaShift_order.2]
  rfl

theorem curveL_order (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    meromorphicOrderAt (RH.DensityFunctional.curveL E) 1 =
      (((Module.finrank ℤ E.toAffine.Point : ℕ) : ℤ) : WithTop ℤ) := by
  have hent := (RH.DensityFunctional.isLFunction_curveL E).1
  have han : AnalyticAt ℂ (RH.DensityFunctional.curveL E) 1 := hent.analyticAt 1
  have hfin := RH.DensityFunctional.analyticOrderAt_curveL_ne_top E
  have hcast : analyticOrderAt (RH.DensityFunctional.curveL E) 1 =
      ((Module.finrank ℤ E.toAffine.Point : ℕ) : ℕ∞) := by
    rw [← RH.DensityFunctional.order_curveL_eq_finrank E]
    exact (Nat.cast_analyticOrderNatAt hfin).symm
  rw [han.meromorphicOrderAt_eq, hcast]
  rfl

/-- **The `+1` of `rank + 1` is the photon's pole**: for every elliptic curve over ℚ there are the tempered coefficients and the factor
`G` of `curve_density_product` with `ord₁(∏ ρ_p(0)) + ord₁ L(photon) = ord₁ L(E, s) = rank E(ℚ)`. -/
theorem rank_plus_one_photon (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (c : Nat.Primes → ℝ) (G : ℂ → ℂ), (∀ p, |c p| ≤ 2) ∧
      (∀ σ : ℝ, 1 < σ → HasProd (fun p : Nat.Primes =>
        ((RH.Hammer.WeilCohnElkies.poissonK (((p : ℕ) : ℝ) ^ (-σ)) (Real.arccos (c p / 2)) : ℝ) : ℂ))
        (densityL (RH.DensityFunctional.curveL E) G ((σ + 1 / 2 : ℝ) : ℂ))) ∧
      meromorphicOrderAt (densityL (RH.DensityFunctional.curveL E) G) 1 + meromorphicOrderAt photonL 1 =
        meromorphicOrderAt (RH.DensityFunctional.curveL E) 1 ∧
      meromorphicOrderAt (RH.DensityFunctional.curveL E) 1 =
        (((Module.finrank ℤ E.toAffine.Point : ℕ) : ℤ) : WithTop ℤ) := by
  obtain ⟨c, G, hc, -, hprod, -, hord, -⟩ := curve_density_product E
  refine ⟨c, G, hc, hprod, ?_, curveL_order E⟩
  rw [hord, photonL_order.2, curveL_order E, ← WithTop.coe_add]
  congr 1; ring

/-- **The same with one prime's photon**: at every prime `q`, `ord₁(∏ ρ_p(0)) + ord₁ (1 − q^{1−s})⁻¹ = rank E(ℚ)`. -/
theorem rank_plus_one_local (E : WeierstrassCurve ℚ) [E.IsElliptic] {q : ℕ} (hq : q.Prime) :
    ∃ G : ℂ → ℂ, meromorphicOrderAt (densityL (RH.DensityFunctional.curveL E) G) 1 +
        meromorphicOrderAt (fun s => (plusFactor q s)⁻¹) 1 =
      (((Module.finrank ℤ E.toAffine.Point : ℕ) : ℤ) : WithTop ℤ) := by
  obtain ⟨c, G, -, -, -, -, hord, -⟩ := curve_density_product E
  refine ⟨G, ?_⟩
  rw [hord, plusChannel_order (by exact_mod_cast hq.one_lt), ← WithTop.coe_add]
  congr 1; ring

end RH.DensityFabric
