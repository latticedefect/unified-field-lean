import Vendor.Whole.Dec25.AbcStacking.ColourClock
import Vendor.Whole.Dec25.TwinObjects.IdealCounts
import Vendor.Whole.Dec18.TurokCmHartnollMp.GeneralSeat
import Vendor.Nov02.BKTheta

/-!
# The crystal over all the times of a hole is a primon gas

Tom, 2026-12-25: "blackholes at the end fo time the primon gas".

**Hartnoll and Yang** (*The conformal primon gas at the end of time*, arXiv:2502.02661): near a singularity the shape of space is a ball on a table in the hyperbolic plane; its quantum waves, added up along the axis `iy` against the tones `y^{s−1}`, give
`L`-functions, the partition functions of gases whose particles are the primes. De Clerck, Hartnoll and Yang (arXiv:2507.08788) have five dimensions of spacetime and the primes of `ℤ[ω]`.

The times `y` of the Kerr holes (`HasTime`) and the shares of the three colours are on that axis (`ColourClock.lean`). Here the same sum is taken of the colours. `bright t = share 0 (t/√3)` is the share of no colour in the time where the flip of a hole is `t ↦ 1/t`.

* `shells`, `bright_flip`: a layer has six places for each ideal of `ℤ[ω]` (`RH.TwinObjects.hex_eq_ideals`), and `bright (1/t) = t · bright t`: the cold end `1` and the hot end `1/t` are one.
* **`gas`**: for `Re s > 1`, `∫ (bright t − 1) t^{s−1} dt = 6 Γ(s) u^{−s} ζ_{ℚ(ω)}(s)`, `u = 2π/√3`: the gas of the primes of `ℤ[ω]`. **`time_reversal`**: the flip is `s ↦ 1 − s`.
* **`silent`**: between the walls, `0 < Re s < 1`, with both ends taken off (`between`, `gas_strip`): a tone in which the crystal over all times is silent has `Re s = ½`. This is the extended Riemann hypothesis for `ℚ(ω)`, which the tree has
  (`RH.GeneralSeat.dchy_eisenstein`), read on the holes.
* **`colour_gas`**: the share of a colour gives the same gas times `(3^s − 1)/2`. The colour is the prime three, and no other prime enters.

**Triviality check.** `gas` is the Mellin transform of the theta function of the hexagonal lattice, known since Epstein and Hecke; `silent` is the tree's theorem carried through it. New are the joins: the variable is the time of a Kerr hole, and the factor of the
colour. In `ζ_{ℚ(ω)} = ζ · L(χ₋₃)` (`RH.CyclotomicStitch`, `dedekindZeta_eq`) a prime `1 mod 3` is two particles, a prime `2 mod 3` one of twice the energy, and `3` one alone.

What is not here: that a hole, or its end, is this gas. Hartnoll–Yang's waves are Maass forms of the billiard; this is a theta function on the same axis, and no map from one to the other is given. The sum over times is over a family of holes, one for each `y`, and not
the life of one.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HolePrimon

open RH.ColourStack RH.ColourGlue
open Filter Topology Set Complex
open scoped Real

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] ZMod.decidableEq Int.instDecidableEq instDecidableEqProd instDecidableEqNat

/-- The field of the crystal's layer, `ℚ(ω)`. -/
abbrev K := CyclotomicField 3 ℚ

instance : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ

/-! ## 1. A layer, shell by shell -/

/-- The heat of a whole layer. -/
def layer (y : ℝ) : ℝ := ∑' z : ℤ × ℤ, heat y z

/-- The number of places at the distance `n`. -/
def places (n : ℕ) : ℕ := (RH.TwinObjects.hex n).card

theorem shells {y : ℝ} (hy : 0 < y) : HasSum (fun n : ℕ => (places n : ℝ) * Real.exp (-(2 * π / 3) * y * n)) (layer y) := by
  have h := (summable_heat hy).hasSum.tsum_fiberwise (fun z : ℤ × ℤ => (quad z).toNat)
  refine h.congr_fun fun n => ?_
  have e : (fun z : ℤ × ℤ => (quad z).toNat) ⁻¹' {n} = ((RH.TwinObjects.hex n : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext z
    have := quad_nonneg z
    simp only [mem_preimage, mem_singleton_iff, Finset.mem_coe, RH.TwinObjects.mem_hex]
    omega
  rw [e, Finset.tsum_subtype' (RH.TwinObjects.hex n) (heat y), Finset.sum_congr rfl fun z hz => (by
    unfold heat
    rw [RH.TwinObjects.mem_hex.1 hz, Int.cast_natCast] : heat y z = Real.exp (-(2 * π / 3) * y * n)), Finset.sum_const, nsmul_eq_mul]
  rfl

theorem places_zero : places 0 = 1 := by decide

theorem places_eq {n : ℕ} (hn : 1 ≤ n) : places n = 6 * RH.NFIdeals.idealCount K n := RH.TwinObjects.hex_eq_ideals K hn

/-- The places of no colour are the whole layer, three times colder. -/
theorem share_zero_layer (y : ℝ) : share 0 y = layer (3 * y) := by
  have h := share_coset 0 y
  rw [Int.cast_zero] at h
  rw [h, layer, ← (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)).tsum_eq]
  refine tsum_congr fun p => ?_
  unfold heat
  congr 1
  have e : quad (place 0 ((Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)) p)) = 3 * quad p := by
    simp only [place, quad, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Equiv.neg_apply]
    ring
  rw [e]
  push_cast
  ring

theorem layer_total {y : ℝ} (hy : 0 < y) : layer y = share 0 y + 2 * share 1 y := total hy

/-- The share of a colour, from the share of no colour at two times. -/
theorem share_one_layer {y : ℝ} (hy : 0 < y) : share 1 y = (share 0 (y / 3) - share 0 y) / 2 := by
  have h := layer_total hy
  rw [share_zero_layer (y / 3), show 3 * (y / 3) = y by ring, h]
  ring

theorem layer_excess {y : ℝ} (hy : 1 ≤ y) : 0 ≤ layer y - 1 ∧ layer y - 1 ≤ (layer 1 - 1) * Real.exp (-(2 * π / 3) * (y - 1)) := by
  have hy0 : 0 < y := by linarith
  have h0 : ∀ y : ℝ, heat y (0, 0) = 1 := fun y => by simp [heat, quad]
  have e : ∀ y : ℝ, 0 < y → layer y - 1 = ∑' z : ℤ × ℤ, if z = (0, 0) then 0 else heat y z := fun y hy => by
    rw [layer, (summable_heat hy).tsum_eq_add_tsum_ite (0, 0), h0]
    ring
  have hs : ∀ y : ℝ, 0 < y → Summable fun z : ℤ × ℤ => if z = (0, 0) then 0 else heat y z := fun y hy => by
    refine Summable.of_nonneg_of_le (fun z => ?_) (fun z => ?_) (summable_heat hy) <;> split_ifs
    · exact le_rfl
    · exact (heat_pos y z).le
    · exact (heat_pos y z).le
    · exact le_rfl
  rw [e y hy0, e 1 one_pos, ← tsum_mul_right]
  refine ⟨tsum_nonneg fun z => ?_, (hs y hy0).tsum_le_tsum (fun z => ?_) ((hs 1 one_pos).mul_right _)⟩
  · split_ifs
    exacts [le_rfl, (heat_pos y z).le]
  · split_ifs with hz
    · rw [zero_mul]
    · have hq : (1 : ℝ) ≤ quad z := by
        have h1 := quad_nonneg z
        have h2 : quad z ≠ 0 := fun k => hz (quad_eq_zero k)
        exact_mod_cast (by omega : 1 ≤ quad z)
      unfold heat
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 : 0 ≤ (y - 1) * ((quad z : ℝ) - 1) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 ≤ 2 * π / 3 * ((y - 1) * ((quad z : ℝ) - 1)) := by have := Real.pi_pos; positivity
      linarith

/-! ## 2. The two ends of time as one pair -/

/-- The share of no colour, in the time in which the flip is `t ↦ 1/t`. -/
def bright (t : ℝ) : ℝ := share 0 (t / √3)

theorem root3 : 0 < √3 ∧ √3 * √3 = 3 := ⟨by positivity, Real.mul_self_sqrt (by norm_num)⟩

theorem bright_layer (t : ℝ) : bright t = layer (√3 * t) := by
  obtain ⟨h1, h2⟩ := root3
  rw [bright, share_zero_layer]
  congr 1
  field_simp
  linear_combination (-t) * h2

/-- **Cold and hot are one**: `bright (1/t) = t · bright t`. -/
theorem bright_flip {t : ℝ} (ht : 0 < t) : bright (1 / t) = t * bright t := by
  obtain ⟨h1, h2⟩ := root3
  have h := flip_zero (y := √3 * t) (by positivity)
  rw [← layer_total (by positivity), ← bright_layer] at h
  rw [bright, show 1 / t / √3 = 1 / (√3 * t) by field_simp, h]
  field_simp

theorem bright_continuous : ContinuousOn bright (Ioi 0) := by
  have h : ContinuousOn (share 0) (Ioi 0) := (share_analytic 0).continuousOn
  exact h.comp (by fun_prop) fun t ht => div_pos ht root3.1

theorem bright_top (r : ℝ) : (fun t => ((bright t : ℝ) : ℂ) - 1) =O[atTop] fun t => t ^ r := by
  obtain ⟨h1, h2⟩ := root3
  have hc : 0 < 2 * π / 3 * √3 := by have := Real.pi_pos; positivity
  have h := (isLittleO_exp_neg_mul_rpow_atTop hc r).isBigO.const_mul_left ((layer 1 - 1) * Real.exp (2 * π / 3))
  refine Asymptotics.IsBigO.trans ?_ h
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hy : 1 ≤ √3 * t := by nlinarith [Real.one_le_sqrt.2 (by norm_num : (1 : ℝ) ≤ 3)]
  obtain ⟨k0, k1⟩ := layer_excess hy
  rw [bright_layer, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg k0, one_mul]
  refine (k1.trans (le_of_eq ?_)).trans (Real.le_norm_self _)
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The share of no colour, with its cold end `1` and its hot end `1/t`. -/
def pair : WeakFEPair ℂ where
  f := fun t => bright t
  g := fun t => bright t
  k := 1
  ε := 1
  f₀ := 1
  g₀ := 1
  hf_int := (continuous_ofReal.comp_continuousOn bright_continuous).locallyIntegrableOn measurableSet_Ioi
  hg_int := (continuous_ofReal.comp_continuousOn bright_continuous).locallyIntegrableOn measurableSet_Ioi
  hk := one_pos
  hε := one_ne_zero
  h_feq := fun t ht => by
    rw [bright_flip ht, Real.rpow_one, one_mul, smul_eq_mul, ofReal_mul]
  hf_top := bright_top
  hg_top := bright_top

/-- The rate at which the nearest places of no colour die out in the time `t`. -/
def unit : ℝ := 2 * π / √3

theorem unit_pos : 0 < unit := by have := Real.pi_pos; unfold unit; positivity

/-- **The gas.** Beyond the wall `Re s = 1`, the crystal over all times is the partition function of the primes of `ℤ[ω]`. -/
theorem gas {s : ℂ} (hs : 1 < s.re) : pair.Λ s = 6 * Gamma s * (unit : ℂ) ^ (-s) * NumberField.dedekindZeta K s := by
  have h1 := (pair.hasMellin (s := s) hs).2
  have hs0 : 0 < s.re := by linarith
  have hL := RH.NFZeta.LSeriesSummable_idealCount K hs
  have hu := unit_pos
  let c : ℕ → ℂ := fun n => if n = 0 then 0 else (places n : ℂ)
  have hF : ∀ t ∈ Ioi (0 : ℝ), HasSum (fun n : ℕ => c n * Real.exp (-(unit * n) * t)) (((bright t : ℝ) : ℂ) - 1) := fun t ht => by
    have ht0 : (0 : ℝ) < t := ht
    have k := (hasSum_ite_sub_hasSum (shells (y := √3 * t) (by have := root3.1; positivity)) 0)
    have k' := Complex.hasSum_ofReal.2 k
    rw [← bright_layer] at k'
    have e0 : ((places 0 : ℝ) * Real.exp (-(2 * π / 3) * (√3 * t) * (0 : ℕ))) = 1 := by rw [places_zero]; simp
    rw [e0, ofReal_sub, ofReal_one] at k'
    refine k'.congr_fun fun n => ?_
    simp only [c]
    split_ifs with h
    · simp
    · have e : -(2 * π / 3) * (√3 * t) * (n : ℝ) = -(unit * n) * t := by
        unfold unit
        obtain ⟨r1, r2⟩ := root3
        field_simp
        linear_combination (-1) * r2
      rw [e, ofReal_mul, ofReal_natCast]
  have hterm : ∀ n : ℕ, c n / ((unit * n : ℝ) : ℂ) ^ s = 6 * (unit : ℂ) ^ (-s) * LSeries.term (fun n => (Nat.card {I : Ideal (NumberField.RingOfIntegers K) // Ideal.absNorm I = n} : ℂ)) s n := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [c]
    · rw [LSeries.term_of_ne_zero hn]
      simp only [c, if_neg hn]
      rw [places_eq (Nat.one_le_iff_ne_zero.2 hn), ofReal_mul, mul_cpow_ofReal_nonneg hu.le (Nat.cast_nonneg n), cpow_neg, ofReal_natCast]
      unfold RH.NFIdeals.idealCount
      push_cast
      field_simp
  have hsum : Summable fun n : ℕ => ‖c n‖ / (unit * n) ^ s.re := by
    have k := (hL.mul_left (6 * (unit : ℂ) ^ (-s))).norm
    refine k.congr fun n => ?_
    rw [← hterm n, norm_div]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [c]
    · rw [norm_cpow_eq_rpow_re_of_pos (mul_pos hu (by exact_mod_cast Nat.pos_of_ne_zero hn))]
  have h2 := hasSum_mellin (a := c) (p := fun n : ℕ => unit * n) (F := fun t => ((bright t : ℝ) : ℂ) - 1) (s := s)
    (fun n => by
      rcases eq_or_ne n 0 with rfl | hn
      · left; simp [c]
      · right; exact mul_pos hu (by exact_mod_cast Nat.pos_of_ne_zero hn)) hs0 hF hsum
  have h3 : HasSum (fun n : ℕ => Gamma s * c n / ((unit * n : ℝ) : ℂ) ^ s) (Gamma s * (6 * (unit : ℂ) ^ (-s) * NumberField.dedekindZeta K s)) := by
    have k := (hL.hasSum.mul_left (6 * (unit : ℂ) ^ (-s))).mul_left (Gamma s)
    refine k.congr_fun fun n => ?_
    rw [mul_div_assoc, hterm n]
  have h4 := h2.unique h3
  rw [← h1]
  refine h4.trans ?_
  ring

/-- **Time reversal**: the flip `t ↦ 1/t` is `s ↦ 1 − s`. -/
theorem time_reversal (s : ℂ) : pair.Λ (1 - s) = pair.Λ s := by
  have e : pair.symm = pair := by
    unfold WeakFEPair.symm pair
    simp only [inv_one]
  have h := pair.functional_equation s
  rw [e] at h
  have k : ((pair.k : ℝ) : ℂ) = 1 := by simp [pair]
  have k' : pair.ε = 1 := rfl
  rw [k, k', one_smul] at h
  exact h

/-! ## 3. Between the two ends of time -/

/-- **Between the walls**: what the crystal has beyond its cold end `1` and its hot end `1/t`, over all times. -/
theorem between {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : HasMellin (fun t : ℝ => ((bright t : ℝ) : ℂ) - 1 - ((t⁻¹ : ℝ) : ℂ)) s (pair.Λ s) := by
  have h := RH.BerryKeating.Theta.hasMellin_strip_vendored pair h0 h1
  have e : (fun x : ℝ => pair.f x - pair.f₀ - (pair.ε * ((x ^ (-pair.k) : ℝ) : ℂ)) * pair.g₀) = fun t : ℝ => ((bright t : ℝ) : ℂ) - 1 - ((t⁻¹ : ℝ) : ℂ) := by
    funext x
    show ((bright x : ℝ) : ℂ) - 1 - (1 * ((x ^ (-(1 : ℝ)) : ℝ) : ℂ)) * 1 = _
    rw [Real.rpow_neg_one, one_mul, mul_one]
  rwa [e] at h

theorem lam_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) : (s - 1) * pair.Λ s = (s - 1) * pair.Λ₀ s - (s - 1) / s + 1 := by
  have e : pair.Λ s = pair.Λ₀ s - 1 / s - 1 / (1 - s) := by
    show pair.Λ₀ s - (1 / s) • (1 : ℂ) - ((1 : ℂ) / (((1 : ℝ) : ℂ) - s)) • (1 : ℂ) = _
    rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one, ofReal_one]
  have h1 : s - 1 ≠ 0 := sub_ne_zero.2 hs1
  have h2 : 1 - s ≠ 0 := sub_ne_zero.2 hs1.symm
  rw [e]
  field_simp
  ring

/-- The gas, continued through the wall. -/
theorem gas_strip {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hz : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * NumberField.dedekindZeta K s) {s : ℂ} (h0 : 0 < s.re)
    (hs1 : s ≠ 1) : (s - 1) * pair.Λ s = 6 * Gamma s * (unit : ℂ) ^ (-s) * g s := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const continuous_re
  have hu : (unit : ℂ) ≠ 0 := by exact_mod_cast unit_pos.ne'
  have hne : ∀ w : ℂ, 0 < w.re → w ≠ 0 := fun w hw k => by rw [k, zero_re] at hw; exact lt_irrefl _ hw
  have d1 : DifferentiableOn ℂ (fun w => (w - 1) * pair.Λ₀ w - (w - 1) / w + 1) {w | 0 < w.re} := fun w hw => by
    have k0 := pair.differentiable_Λ₀ w
    have k1 := hne w hw
    exact ((((differentiableAt_id.sub_const 1).mul k0).sub ((differentiableAt_id.sub_const 1).div differentiableAt_id k1)).add_const 1).differentiableWithinAt
  have d2 : DifferentiableOn ℂ (fun w => 6 * Gamma w * (unit : ℂ) ^ (-w) * g w) {w | 0 < w.re} := fun w hw => by
    have k0 : DifferentiableAt ℂ Gamma w := differentiableAt_Gamma w fun m k => by
      have hw' : 0 < w.re := hw
      rw [k] at hw'
      simp at hw'
      exact absurd hw' (not_lt.2 (Nat.cast_nonneg m))
    have k1 : DifferentiableAt ℂ (fun w : ℂ => (unit : ℂ) ^ (-w)) w := (differentiableAt_id.neg).const_cpow (Or.inl hu)
    exact (((k0.const_mul 6).mul k1).mul (hg w)).differentiableWithinAt
  have hc : IsPreconnected {w : ℂ | 0 < w.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (2 : ℂ) ∈ {w : ℂ | 0 < w.re} := by simp
  have key := (d1.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq (d2.analyticOnNhd ho) hc h2 (by
    have hn : {w : ℂ | 1 < w.re} ∈ 𝓝 (2 : ℂ) := (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [hn] with w hw
    have hw' : 1 < w.re := hw
    have k1 : w ≠ 1 := fun k => by rw [k, one_re] at hw'; exact lt_irrefl _ hw'
    rw [← lam_eq (hne w (by linarith)) k1, gas hw', hz w hw']
    ring)
  rw [lam_eq (hne s h0) hs1]
  exact key h0

/-- **The silent tones.** Between the walls, a tone `t^{s−1}` in which the crystal over all times is silent has `Re s = ½`, and with it all that Hartnoll–Yang and Boyle–Turok say of such a point (`RH.GeneralSeat.Seat`). -/
theorem silent {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : mellin (fun t : ℝ => ((bright t : ℝ) : ℂ) - 1 - ((t⁻¹ : ℝ) : ℂ)) s = 0) :
    s.re = 1 / 2 ∧ RH.GeneralSeat.Seat s := by
  obtain ⟨g, hg, hgz, hseat⟩ := RH.GeneralSeat.dchy_eisenstein
  rw [(between h0 h1).2] at hz
  have hs1 : s ≠ 1 := fun k => by rw [k, one_re] at h1; exact lt_irrefl _ h1
  have h := gas_strip hg hgz h0 hs1
  rw [hz, mul_zero] at h
  have hu : (unit : ℂ) ≠ 0 := by exact_mod_cast unit_pos.ne'
  have hG : Gamma s ≠ 0 := Gamma_ne_zero_of_re_pos h0
  have hp : (unit : ℂ) ^ (-s) ≠ 0 := by rw [Ne, cpow_eq_zero_iff]; exact fun k => hu k.1
  have g0 : g s = 0 := (mul_eq_zero.1 h.symm).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hG) hp)
  have hS := hseat s h0 h1 g0
  refine ⟨?_, hS⟩
  have k := congrArg re hS.swap
  simp at k
  linarith

/-! ## 4. The colours -/

/-- The share of no colour, over all the times `y` of the holes. -/
theorem colourless_gas {s : ℂ} (hs : 1 < s.re) : HasMellin (fun y : ℝ => ((share 0 y : ℝ) : ℂ) - 1) s
    (6 * Gamma s * ((2 * π : ℝ) : ℂ) ^ (-s) * NumberField.dedekindZeta K s) := by
  obtain ⟨r1, r2⟩ := root3
  have h := pair.hasMellin (s := s) hs
  have e : (fun y : ℝ => ((share 0 y : ℝ) : ℂ) - 1) = fun y : ℝ => (fun t : ℝ => pair.f t - pair.f₀) (√3 * y) := by
    funext y
    show _ = ((bright (√3 * y) : ℝ) : ℂ) - 1
    rw [bright, mul_div_cancel_left₀ _ r1.ne']
  rw [e]
  refine ⟨(MellinConvergent.comp_mul_left r1).2 h.1, ?_⟩
  rw [mellin_comp_mul_left (fun t : ℝ => pair.f t - pair.f₀) s r1, h.2, gas hs, smul_eq_mul]
  have e2 : (2 * π : ℝ) = √3 * unit := by unfold unit; field_simp
  rw [e2, ofReal_mul, mul_cpow_ofReal_nonneg r1.le unit_pos.le]
  ring

/-- **The colour is the prime three**: over all times the share of a colour is that of no colour times `(3^s − 1)/2`, and no other prime enters. -/
theorem colour_gas {s : ℂ} (hs : 1 < s.re) : HasMellin (fun y : ℝ => ((share 1 y : ℝ) : ℂ)) s
    (((3 : ℂ) ^ s - 1) / 2 * (6 * Gamma s * ((2 * π : ℝ) : ℂ) ^ (-s) * NumberField.dedekindZeta K s)) := by
  have h := colourless_gas hs
  have t1 : (0 : ℝ) < 1 / 3 := by norm_num
  have c1 := (MellinConvergent.comp_mul_left (f := fun y : ℝ => ((share 0 y : ℝ) : ℂ) - 1) (s := s) t1).2 h.1
  have h2 : HasMellin (fun y : ℝ => ((share 0 (1 / 3 * y) : ℝ) : ℂ) - 1) s ((3 : ℂ) ^ s * (6 * Gamma s * ((2 * π : ℝ) : ℂ) ^ (-s) * NumberField.dedekindZeta K s)) := by
    refine ⟨c1, ?_⟩
    rw [mellin_comp_mul_left (fun y : ℝ => ((share 0 y : ℝ) : ℂ) - 1) s t1, h.2, smul_eq_mul]
    congr 1
    rw [show ((1 / 3 : ℝ) : ℂ) = ((3 : ℝ) : ℂ)⁻¹ by push_cast; norm_num, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg (by norm_num)]; exact Real.pi_pos.ne), cpow_neg, inv_inv]
    norm_num
  have h3 := hasMellin_const_smul (hasMellin_sub h2.1 h.1).1 (1 / 2 : ℂ)
  rw [(hasMellin_sub h2.1 h.1).2, h2.2, h.2] at h3
  have e : ∀ y ∈ Ioi (0 : ℝ), ((share 1 y : ℝ) : ℂ) = (1 / 2 : ℂ) • ((((share 0 (1 / 3 * y) : ℝ) : ℂ) - 1) - (((share 0 y : ℝ) : ℂ) - 1)) := fun y hy => by
    rw [share_one_layer hy, show y / 3 = 1 / 3 * y by ring, smul_eq_mul]
    push_cast
    ring
  refine ⟨h3.1.congr_fun (fun y hy => ?_) measurableSet_Ioi, ?_⟩
  · simp only
    rw [e y hy]
  · rw [RH.BerryKeating.Theta.mellin_congr_pos (fun t ht => e t ht), h3.2, smul_eq_mul]
    ring

end RH.HolePrimon

#print axioms RH.HolePrimon.shells
#print axioms RH.HolePrimon.bright_flip
#print axioms RH.HolePrimon.gas
#print axioms RH.HolePrimon.time_reversal
#print axioms RH.HolePrimon.between
#print axioms RH.HolePrimon.gas_strip
#print axioms RH.HolePrimon.silent
#print axioms RH.HolePrimon.colourless_gas
#print axioms RH.HolePrimon.colour_gas
