import Vendor.Whole.Dec25.AbcStacking.CornerWave

/-!
# A hole's spin is the prime two and a crystal's colour the prime three

Tom, 2026-12-25: "3 is color … 111 is time", 2026-12-26: "push and keep chasing".

`HolePrimon.lean`: over all the times of the holes the share of a colour is the gas of the crystal times `(3^s − 1)/2`, so only the prime three knows the colour. `CornerWave.lean`: the mass of the holes is such a gas too, over `ℤ[i]`. Here is the
spin, and one law for both. For a function `f` of the time and a prime `p` let `charge p f y = (f(y/p) − f(y))/(p − 1)`: what `f` gains when the time is cut to a `p`-th, shared among the `p − 1` charges that are not zero.

* **`spin_is_charge`**: the spin `a` of the holes is the charge of `2` in their mass, both in units of the mean over the ergosurface; `hole_spin`: `M + a` is the mass at half the time. **`colour_is_charge`**: the share of a colour is the charge of `3` in the share
  of no colour.
* **`charge_gas`**: over all the times, a charge has the gas of what it is a charge of, times `(p^s − 1)/(p − 1)`. **`spin_gas`**: `2^s − 1` for the spin. `gap_gas`: `2^{1−s} − 1` for the gap of the horizons, which is the spin with the time reversed.
* `spin_silent`, `colour_silent`: with the hot end taken off, a tone between the walls in which the spin, or the colour, is silent has `Re s = ½`: the factor has no zero there (`factor_ne`), so these are the silent tones of the mass and of the crystal.
* **`one_kind_iff`**: `2` and `3` are the primes for which every charge that is not zero is `1` or its opposite. For a larger prime there are charges of different kinds, whose shares need not be the same, and one law for all of them is not to be expected.

**Triviality check.** `spin_is_charge` is `θ₂(τ)² = θ₃(τ/2)² − θ₃(τ)²`, and in the tree the halving of the time by the two horizons (`RH.HoleComplexTime.axis_kerr`); its cubic twin is `share_one_layer`. The factor is the change of variable `y ↦ y/p`. New is the one law, and that its two cases are the spin of a
hole and the colour of a crystal: `2` and `3` are the primes that ramify in `ℤ[i]` and in `ℤ[ω]`, the one particle of each gas that stands alone.

What is not here: the spin of a particle. `a` is the angular momentum of a hole divided by its mass. That `2` is also the centre of `SU(2)` and `3` that of `SU(3)` is a likeness and no theorem of this file.
-/

set_option autoImplicit false

noncomputable section

namespace RH.SpinPrime

open RH.ColourStack RH.HolePrimon RH.CornerWave RH.HoleComplexTime RH.HalphenFlow RH.GaussMean RH.Paths.Scattering
open Filter Topology Set Complex
open scoped Real

/-! ## 1. One law -/

/-- The charge of the prime `p` in `f`: what `f` gains when the time is cut to a `p`-th, shared among the `p − 1` charges that are not zero. -/
def charge (p : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ := (f (y / p) - f y) / (p - 1)

/-- **The spin is the charge of the prime two in the mass.** -/
theorem spin_is_charge {y : ℝ} (hy : 0 < y) : aY y = charge 2 mY y := by
  have hy2 : 0 < y / 2 := by positivity
  obtain ⟨h1, h2, h3⟩ := axis_kerr hy2
  rw [show 2 * (y / 2) = y by ring] at h2 h3
  unfold RH.KerrComplexTime.rp at h2
  unfold RH.KerrComplexTime.rm at h3
  unfold charge
  linarith

/-- **The colour is the charge of the prime three in the share of no colour.** -/
theorem colour_is_charge {y : ℝ} (hy : 0 < y) : share 1 y = charge 3 (share 0) y := by
  rw [share_one_layer hy, charge]
  norm_num

/-- The gap of the horizons is the mass at twice the time, twice, less the mass. -/
theorem gap_from_mass {y : ℝ} (hy : 0 < y) : dY y = 2 * mY (2 * y) - mY y := by
  obtain ⟨h1, h2, -⟩ := axis_kerr hy
  unfold RH.KerrComplexTime.rp at h2
  linarith

/-- **The spin of every hole**: what its mass would gain at half its time. -/
theorem hole_spin {M a y : ℝ} (ht : HasTime M a y) : a = mean (RH.KerrComplexTime.D M a) M * (mY (y / 2) - mY y) ∧ M + a = mean (RH.KerrComplexTime.D M a) M * mY (y / 2) := by
  obtain ⟨hy, c, hc, hM, ha⟩ := ht
  have hs : mean (RH.KerrComplexTime.D M a) M = c := scale_is_agm hy hc hM ha
  have h := spin_is_charge hy
  unfold charge at h
  rw [hs]
  have k : aY y = mY (y / 2) - mY y := by rw [h]; ring
  refine ⟨by rw [← k]; exact ha, ?_⟩
  have e : M + a = c * (mY y + aY y) := by rw [mul_add, ← hM, ← ha]
  rw [e, k]
  ring

/-! ## 2. Over all the times -/

/-- **The gas of a charge** is the gas of what it is a charge of, times `(p^s − 1)/(p − 1)`. The hot end `c/y` may be taken off or not. -/
theorem charge_gas {f : ℝ → ℝ} {c p : ℝ} (hp : 1 < p) {s G : ℂ} (h : HasMellin (fun y : ℝ => ((f y : ℝ) : ℂ) - 1 - ((c / y : ℝ) : ℂ)) s G) :
    HasMellin (fun y : ℝ => ((charge p f y : ℝ) : ℂ) - ((c / y : ℝ) : ℂ)) s (((p : ℂ) ^ s - 1) / (p - 1) * G) := by
  have hp0 : 0 < p := by linarith
  have hi : 0 < p⁻¹ := inv_pos.2 hp0
  have hp1 : (p : ℂ) - 1 ≠ 0 := by
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    exact_mod_cast this
  let g : ℝ → ℂ := fun y => ((f y : ℝ) : ℂ) - 1 - ((c / y : ℝ) : ℂ)
  have hg : HasMellin g s G := h
  have h1 : MellinConvergent (fun y => g (p⁻¹ * y)) s := (MellinConvergent.comp_mul_left hi).2 hg.1
  have h2 : mellin (fun y => g (p⁻¹ * y)) s = (p : ℂ) ^ s * G := by
    rw [mellin_comp_mul_left g s hi, hg.2, smul_eq_mul, ofReal_inv, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg hp0.le]; exact Real.pi_pos.ne), cpow_neg, inv_inv]
  have h3 := hasMellin_sub h1 hg.1
  have h4 := hasMellin_const_smul h3.1 (1 / ((p : ℂ) - 1))
  rw [h3.2, h2, hg.2, smul_eq_mul] at h4
  have e : ∀ y ∈ Ioi (0 : ℝ), ((charge p f y : ℝ) : ℂ) - ((c / y : ℝ) : ℂ) = (1 / ((p : ℂ) - 1)) • (g (p⁻¹ * y) - g y) := fun y hy => by
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hy)
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    simp only [g, charge, smul_eq_mul]
    rw [show p⁻¹ * y = y / p by ring]
    push_cast
    field_simp
    ring
  refine ⟨h4.1.congr_fun (fun y hy => ?_) measurableSet_Ioi, ?_⟩
  · simp only
    rw [e y hy]
  · rw [RH.BerryKeating.Theta.mellin_congr_pos (fun t ht => e t ht), h4.2]
    ring

/-- No tone right of `Re s = 0` is silenced by the factor. -/
theorem factor_ne {p : ℝ} (hp : 1 < p) {s : ℂ} (hs : 0 < s.re) : ((p : ℂ) ^ s - 1) / (p - 1) ≠ 0 := by
  have hp0 : 0 < p := by linarith
  refine div_ne_zero (fun k => ?_) ?_
  · have h1 : ‖(p : ℂ) ^ s‖ = 1 := by rw [sub_eq_zero.1 k, norm_one]
    rw [norm_cpow_eq_rpow_re_of_pos hp0] at h1
    exact (Real.one_lt_rpow hp hs).ne' h1
  · have : (p : ℝ) - 1 ≠ 0 := by linarith
    exact_mod_cast this

/-- **The spin over all the times of the holes**: the gas of the mass, times `2^s − 1`. Only the prime two knows the spin. -/
theorem spin_gas {s : ℂ} (hs : 1 < s.re) : HasMellin (fun y : ℝ => ((aY y : ℝ) : ℂ)) s (((2 : ℂ) ^ s - 1) * (2 * eisStar UpperHalfPlane.I s)) := by
  have h := charge_gas (f := mY) (c := 0) (p := 2) one_lt_two (s := s) (by simpa using mass_gas hs)
  have e : ∀ y ∈ Ioi (0 : ℝ), ((aY y : ℝ) : ℂ) = ((charge 2 mY y : ℝ) : ℂ) - ((0 / y : ℝ) : ℂ) := fun y hy => by
    rw [spin_is_charge hy, zero_div, ofReal_zero, sub_zero]
  have k : (((2 : ℝ) : ℂ) ^ s - 1) / (((2 : ℝ) : ℂ) - 1) = (2 : ℂ) ^ s - 1 := by push_cast; norm_num
  rw [k] at h
  refine ⟨h.1.congr_fun (fun y hy => ?_) measurableSet_Ioi, ?_⟩
  · simp only
    rw [e y hy]
  · rw [RH.BerryKeating.Theta.mellin_congr_pos (fun t ht => e t ht), h.2]

/-- The gap over all the times, `2^{1−s} − 1` times the gas of the mass: the factor of the spin with the time reversed. -/
theorem gap_gas {s : ℂ} (hs : 1 < s.re) : HasMellin (fun y : ℝ => ((dY y : ℝ) : ℂ) - 1) s (((2 : ℂ) ^ (1 - s) - 1) * (2 * eisStar UpperHalfPlane.I s)) := by
  have h := mass_gas hs
  let g : ℝ → ℂ := fun y => ((mY y : ℝ) : ℂ) - 1
  have h1 : MellinConvergent (fun y => g (2 * y)) s := (MellinConvergent.comp_mul_left two_pos).2 h.1
  have h2 : mellin (fun y => g (2 * y)) s = (2 : ℂ) ^ (-s) * (2 * eisStar UpperHalfPlane.I s) := by
    rw [mellin_comp_mul_left g s two_pos, h.2, smul_eq_mul]
    push_cast
    rfl
  have h3 := hasMellin_const_smul h1 (2 : ℂ)
  have h4 := hasMellin_sub h3.1 h.1
  rw [h3.2, h2, h.2, smul_eq_mul] at h4
  have e : ∀ y ∈ Ioi (0 : ℝ), ((dY y : ℝ) : ℂ) - 1 = (2 : ℂ) • g (2 * y) - (((mY y : ℝ) : ℂ) - 1) := fun y hy => by
    rw [gap_from_mass hy, smul_eq_mul]
    simp only [g]
    push_cast
    ring
  have k : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by rw [sub_eq_add_neg, cpow_add _ _ two_ne_zero, cpow_one]
  refine ⟨h4.1.congr_fun (fun y hy => ?_) measurableSet_Ioi, ?_⟩
  · simp only
    rw [e y hy]
  · rw [RH.BerryKeating.Theta.mellin_congr_pos (fun t ht => e t ht), h4.2, k]
    ring

/-! ## 3. Between the ends of time -/

theorem mass_strip {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) : HasMellin (fun y : ℝ => ((mY y : ℝ) : ℂ) - 1 - ((1 / y : ℝ) : ℂ)) s (2 * eisStar UpperHalfPlane.I s) := by
  have h := RH.BerryKeating.Theta.hasMellin_strip_vendored (latPair UpperHalfPlane.I) h0 h1
  have e : ∀ x ∈ Ioi (0 : ℝ), ((mY x : ℝ) : ℂ) - 1 - ((1 / x : ℝ) : ℂ) = (latPair UpperHalfPlane.I).f x - (latPair UpperHalfPlane.I).f₀ -
      ((latPair UpperHalfPlane.I).ε * ((x ^ (-(latPair UpperHalfPlane.I).k) : ℝ) : ℂ)) * (latPair UpperHalfPlane.I).g₀ := fun x hx => by
    show _ = latTheta UpperHalfPlane.I x - 1 - (1 * ((x ^ (-(1 : ℝ)) : ℝ) : ℂ)) * 1
    rw [Real.rpow_neg_one, one_mul, mul_one, mass_at_flat hx, one_div]
  have k : 2 * eisStar UpperHalfPlane.I s = (latPair UpperHalfPlane.I).Λ s := by unfold eisStar; ring
  rw [k]
  refine ⟨h.1.congr_fun (fun y hy => ?_) measurableSet_Ioi, ?_⟩
  · simp only
    rw [e y hy]
  · rw [RH.BerryKeating.Theta.mellin_congr_pos (fun t ht => e t ht), h.2]

/-- **The silent tones of the spin** are those of the mass, and have `Re s = ½`. -/
theorem spin_silent {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : mellin (fun y : ℝ => ((aY y : ℝ) : ℂ) - ((1 / y : ℝ) : ℂ)) s = 0) : s.re = 1 / 2 := by
  have hm := mass_strip h0 h1
  have h := charge_gas (f := mY) (c := 1) one_lt_two hm
  have e : ∀ y : ℝ, 0 < y → ((aY y : ℝ) : ℂ) - ((1 / y : ℝ) : ℂ) = ((charge 2 mY y : ℝ) : ℂ) - ((1 / y : ℝ) : ℂ) := fun y hy => by rw [spin_is_charge hy]
  rw [RH.BerryKeating.Theta.mellin_congr_pos e, h.2] at hz
  have k := (mul_eq_zero.1 hz).resolve_left (factor_ne one_lt_two h0)
  refine (mass_silent h0 h1 ?_).1
  rw [← k, ← hm.2]
  exact RH.BerryKeating.Theta.mellin_congr_pos (fun y _ => by rw [one_div]) s

theorem share_strip {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    HasMellin (fun y : ℝ => ((share 0 y : ℝ) : ℂ) - 1 - ((1 / √3 / y : ℝ) : ℂ)) s ((√3 : ℂ) ^ (-s) * pair.Λ s) := by
  obtain ⟨r1, r2⟩ := root3
  have h := between h0 h1
  let g : ℝ → ℂ := fun t => ((bright t : ℝ) : ℂ) - 1 - ((t⁻¹ : ℝ) : ℂ)
  have e : (fun y : ℝ => ((share 0 y : ℝ) : ℂ) - 1 - ((1 / √3 / y : ℝ) : ℂ)) = fun y => g (√3 * y) := by
    funext y
    simp only [g]
    rw [bright, mul_div_cancel_left₀ _ r1.ne', show (1 / √3 / y : ℝ) = (√3 * y)⁻¹ by rw [one_div, div_eq_mul_inv, mul_inv]]
  rw [e]
  exact ⟨(MellinConvergent.comp_mul_left r1).2 h.1, by rw [mellin_comp_mul_left g s r1, h.2, smul_eq_mul]⟩

/-- **The silent tones of the colour** are those of the crystal, and have `Re s = ½`. -/
theorem colour_silent {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : mellin (fun y : ℝ => ((share 1 y : ℝ) : ℂ) - ((1 / √3 / y : ℝ) : ℂ)) s = 0) : s.re = 1 / 2 := by
  have h3 : (1 : ℝ) < 3 := by norm_num
  have h := charge_gas (f := share 0) (c := 1 / √3) h3 (share_strip h0 h1)
  have e : ∀ y : ℝ, 0 < y → ((share 1 y : ℝ) : ℂ) - ((1 / √3 / y : ℝ) : ℂ) = ((charge 3 (share 0) y : ℝ) : ℂ) - ((1 / √3 / y : ℝ) : ℂ) := fun y hy => by rw [colour_is_charge hy]
  rw [RH.BerryKeating.Theta.mellin_congr_pos e, h.2] at hz
  have k := (mul_eq_zero.1 hz).resolve_left (factor_ne h3 h0)
  have hr : (√3 : ℂ) ^ (-s) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun q => root3.1.ne' (by exact_mod_cast q.1)
  have hL := (mul_eq_zero.1 k).resolve_left hr
  exact (silent h0 h1 (by rw [(between h0 h1).2, hL])).1

/-! ## 4. Why two and three -/

/- The grh-compact port makes `Classical.decEq` an instance (see `RH.GlobalShtuka`); keep the computable ones. -/
attribute [local instance 10000] ZMod.decidableEq in
theorem kind_two : ∀ a : ZMod 2, a ≠ 0 → a = 1 ∨ a = -1 := by decide

attribute [local instance 10000] ZMod.decidableEq in
theorem kind_three : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = -1 := by decide

/-- **Two and three are the primes with one kind of charge**: any charge that is not zero is `1` or its opposite. -/
theorem one_kind_iff {p : ℕ} [hp : Fact p.Prime] : (∀ a : ZMod p, a ≠ 0 → a = 1 ∨ a = -1) ↔ p ≤ 3 := by
  constructor
  · intro h
    by_contra k
    have hp5 : 3 < p := not_le.1 k
    have h2 : ((2 : ℕ) : ZMod p) ≠ 0 := fun q => by
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 p).1 q)
      omega
    have h1 : ((1 : ℕ) : ZMod p) ≠ 0 := fun q => by
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 1 p).1 q)
      omega
    have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := fun q => by
      have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 p).1 q)
      omega
    push_cast at h1 h2 h3
    rcases h 2 h2 with q | q
    · exact h1 (by linear_combination q)
    · exact h3 (by linear_combination q)
  · intro h
    have h2 := hp.out.two_le
    interval_cases p
    · exact kind_two
    · exact kind_three

end RH.SpinPrime

#print axioms RH.SpinPrime.spin_is_charge
#print axioms RH.SpinPrime.colour_is_charge
#print axioms RH.SpinPrime.gap_from_mass
#print axioms RH.SpinPrime.hole_spin
#print axioms RH.SpinPrime.charge_gas
#print axioms RH.SpinPrime.spin_gas
#print axioms RH.SpinPrime.gap_gas
#print axioms RH.SpinPrime.spin_silent
#print axioms RH.SpinPrime.colour_silent
#print axioms RH.SpinPrime.one_kind_iff
