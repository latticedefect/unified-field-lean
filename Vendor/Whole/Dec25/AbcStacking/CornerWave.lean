import Vendor.Whole.Dec25.AbcStacking.HolePrimon
import Vendor.Whole.Dec24.EisensteinTorus.TorusEisenstein
import Vendor.Whole.Dec22.HartnollAdelic.VeiledBilliard
import Vendor.Whole.Dec22.HartnollAdelic.WaveCoeff
import Vendor.Whole.Dec18.TurokCmHartnollMp.FriedmannBilliard
import Vendor.Nov02.DLadderLow

/-!
# The mass of a hole and the colour of a crystal are one wave at the two corners of the table

Tom, 2026-12-25: "blackholes at the end fo time the primon gas", "Push, keep chasing".

`HolePrimon.lean` left open a map from Hartnoll and Yang's waves to the crystal. Their table is the half of the modular triangle, with the corners `i` and `ρ = e^{iπ/3}`; its points are shapes of space near a singularity. A point `z` is also the shape of a lattice in the plane, with the heat
`latTheta z t = ∑ e^{−πt|mz + n|²/Im z}`, and over all `t` this heat is `2 E*(z, s)`, the Eisenstein series: the wave that comes in from the cusp, `y^s + φ(s) y^{1−s}` far out (`RH.Paths.Scattering`).

* `corners`: `i` is the flat universe with as much radiation as dark energy, `ρ` the universe with its three exponents equal (`RH.FriedmannBilliard`).
* **`waves_silent`**: each of Hartnoll–Yang's waves (`RH.BilliardBound.HeckeWave`) vanishes at both corners. `scatter_even`: they are odd under the reflection of the table, and the wave from the cusp is even: it is the one their walls leave out.
* **`crystal_wave`**: the crystal over all the times of a hole is `2 E*(ρ, s)` (`crystal_at_round`: its share of no colour is the heat of the lattice at `ρ`).
* **`hole_mass`**: the mass of a Kerr hole, in units of the mean over its ergosurface, is the heat of the lattice at `i`, the square one, at the time of the hole (`mass_at_flat`). **`mass_gas`**, **`mass_primon`**: over all times it is `2 E*(i, s) = 4 π^{−s} Γ(s) ζ(s) L(χ₄, s)`,
  the gas of the primes of `ℤ[i]`. `mass_silent`: its silent tones between the walls have `Re s = ½`.

So the two complex primon gases of De Clerck, Hartnoll and Yang (arXiv:2507.08788), over `ℤ[i]` and `ℤ[ω]`, are here the mass and the colour, the values of one wave at the two corners.

**Triviality check.** The Eisenstein series at the two CM points is classical, and the tree has it at `ρ` for the SU(3) torus (`RH.EisensteinTorus.eisStar_rho`) and at `i` as the sum over `ℤ²` (`RH.DLadder.Low`). `hole_mass` is `θ₃(iy)² = ∑ e^{−πy(m² + n²)}`. New is that the first factor is a mass, by
`HasTime`, and that the two are one wave.

What is not here: a dynamics in which a hole sits at a corner of the table. The corner is the shape of the lattice whose heat the mass is; the time of the hole is the time of that heat, not a place on the table.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CornerWave

open RH.HolePrimon RH.EisensteinTorus RH.HoleComplexTime RH.HalphenFlow RH.GaussMean RH.ColourGlue SPPort RH.Paths.Scattering RH.BilliardBound
open Filter Topology Set Complex
open scoped Real

/-! ## 1. The two corners -/

/-- The corner `i` is the flat universe with as much radiation as dark energy, the corner `ρ` the universe with its three exponents equal. -/
theorem corners : RH.FriedmannBilliard.pt 1 0 1 = ((UpperHalfPlane.I : UpperHalfPlane) : ℂ) ∧ RH.FriedmannBilliard.pt 1 (1 / 3) 1 = ((rho : UpperHalfPlane) : ℂ) := by
  obtain ⟨h1, h2⟩ := RH.FriedmannBilliard.corner_universes
  refine ⟨h1.trans UpperHalfPlane.coe_I.symm, h2.trans ?_⟩
  rw [RH.Vesica.attractor_isotropic]
  apply Complex.ext
  · show (1 / 2 : ℝ) = rho.re
    rw [rho_re]
  · show √3 / 2 = rho.im
    rw [rho_im]

theorem norm_rho : ‖((rho : UpperHalfPlane) : ℂ)‖ = 1 := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h : Complex.normSq ((rho : UpperHalfPlane) : ℂ) = 1 := by
    rw [Complex.normSq_apply]
    show rho.re * rho.re + rho.im * rho.im = 1
    rw [rho_re, rho_im]
    linear_combination (1 / 4) * h3
  rw [← Real.sqrt_one, ← h]
  rfl

/-! ## 2. The waves of the table, and the one that comes in from the cusp -/

/-- **Hartnoll–Yang's waves are silent at both corners.** -/
theorem waves_silent {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (h : HeckeWave ψ s lam) : ψ (UpperHalfPlane.I : UpperHalfPlane) = 0 ∧ ψ (rho : UpperHalfPlane) = 0 :=
  ⟨(hz_walls h.inv h.odd UpperHalfPlane.I).2.2 (by rw [UpperHalfPlane.coe_I, norm_I]), (hz_walls h.inv h.odd rho).2.2 norm_rho⟩

theorem latQ_sig (z : UpperHalfPlane) (p : ℤ × ℤ) : latQ (sig z) p = latQ z (p.1, -p.2) := by
  rw [latQ_eq, latQ_eq]
  have h1 : (sig z).re = -z.re := by
    show (-(starRingEnd ℂ) (z : ℂ)).re = -z.re
    simp
  have h2 : (sig z).im = z.im := by
    show (-(starRingEnd ℂ) (z : ℂ)).im = z.im
    simp
  rw [h1, h2]
  push_cast
  ring

/-- The heat of the lattice of the shape `z` does not see the reflection of the table. -/
theorem theta_even (z : UpperHalfPlane) (t : ℝ) : latTheta (sig z) t = latTheta z t := by
  unfold latTheta
  rw [← (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.neg ℤ)).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [latQ_sig]
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, Equiv.refl_apply, Equiv.neg_apply, neg_neg]

/-- Two pairs with the same function at positive times have the same transform. -/
theorem lam_congr {P Q : WeakFEPair ℂ} (hf : ∀ t, 0 < t → P.f t = Q.f t) (hk : P.k = Q.k) (he : P.ε = Q.ε) (h0 : P.f₀ = Q.f₀) (h1 : P.g₀ = Q.g₀) (s : ℂ) : P.Λ s = Q.Λ s := by
  have e : P.f_modif = Q.f_modif := by
    unfold WeakFEPair.f_modif
    rw [hk, he, h0, h1]
    congr 1
    · exact Set.indicator_congr fun x hx => by rw [hf x (lt_trans one_pos hx)]
    · exact Set.indicator_congr fun x hx => by rw [hf x hx.1]
  unfold WeakFEPair.Λ WeakFEPair.Λ₀
  rw [e, hk, he, h0, h1]

/-- **The wave that comes in from the cusp is even**, where Hartnoll–Yang's are odd: it is the one their walls leave out. -/
theorem scatter_even (z : UpperHalfPlane) (s : ℂ) : eisStar (sig z) s = eisStar z s := by
  unfold eisStar
  rw [lam_congr (P := latPair (sig z)) (Q := latPair z) (fun t _ => theta_even z t) rfl rfl rfl rfl]

/-! ## 3. The corner of the round universe: the colour -/

/-- **The share of no colour is the heat of the lattice at the corner `ρ`.** -/
theorem crystal_at_round (t : ℝ) : ((bright t : ℝ) : ℂ) = latTheta rho t := by
  rw [bright_layer, layer, latTheta, ofReal_tsum]
  refine tsum_congr fun p => ?_
  obtain ⟨r1, r2⟩ := root3
  rw [latQ_rho, RH.ColourStack.heat, quad]
  congr 2
  push_cast
  field_simp
  linear_combination (-(t * ((p.1 : ℝ) ^ 2 + p.1 * p.2 + (p.2 : ℝ) ^ 2))) * r2

/-- **The crystal over all the times of a hole is the wave from the cusp, at the round universe.** -/
theorem crystal_wave (s : ℂ) : pair.Λ s = 2 * eisStar rho s := by
  unfold eisStar
  rw [lam_congr (P := pair) (Q := latPair rho) (fun t _ => crystal_at_round t) rfl rfl rfl rfl]
  ring

/-! ## 4. The corner of the flat universe: the mass -/

/-- **The mass is the heat of the square lattice**, the lattice at the corner `i`. -/
theorem mass_at_flat {y : ℝ} (hy : 0 < y) : ((mY y : ℝ) : ℂ) = latTheta UpperHalfPlane.I y := by
  have hs : Summable fun n : ℤ => ((Real.exp (-π * y * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    have h := RH.ColourStack.summable_gauss (b := π * y) (by have := Real.pi_pos; positivity)
    refine Complex.ofRealCLM.summable (h.congr fun n => ?_)
    congr 1
    ring
  have h3 : Θ₃ (iy y hy) = ∑' n : ℤ, ((Real.exp (-π * y * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    unfold Θ₃
    refine tsum_congr fun n => ?_
    rw [Θ₃_term, ofReal_exp]
    congr 1
    show (π : ℂ) * I * (n : ℂ) ^ 2 * (I * y) = _
    push_cast
    linear_combination ((π : ℂ) * (n : ℂ) ^ 2 * y) * I_sq
  have h4 : ((mY y : ℝ) : ℂ) = Θ₃ (iy y hy) ^ 2 := by
    unfold mY
    rw [real_eq theta3_real hy]
    push_cast
    rfl
  rw [h4, h3, sq, tsum_mul_tsum_of_summable_norm hs.norm hs.norm, latTheta]
  refine tsum_congr fun p => ?_
  rw [← ofReal_mul, ← Real.exp_add, latQ_eq]
  congr 2
  simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im]
  ring

/-- **The mass of every hole**, in units of the mean over its ergosurface, is the heat of the square lattice at the time of the hole. -/
theorem hole_mass {M a y : ℝ} (ht : HasTime M a y) : ((M : ℝ) : ℂ) = ((mean (RH.KerrComplexTime.D M a) M : ℝ) : ℂ) * latTheta UpperHalfPlane.I y := by
  obtain ⟨hy, c, hc, hM, ha⟩ := ht
  have hs : mean (RH.KerrComplexTime.D M a) M = c := scale_is_agm hy hc hM ha
  rw [hs, ← mass_at_flat hy, ← ofReal_mul, ← hM]

open RH.DLadder.Low in
/-- The transform of the mass is that of the tree's square lattice. -/
theorem mass_pair (s : ℂ) : (latPair UpperHalfPlane.I).Λ s = Z2FE.Λ s := by
  refine lam_congr (P := latPair UpperHalfPlane.I) (Q := Z2FE) (fun t ht => ?_) rfl rfl rfl rfl s
  have h1 := (hasSum_Z2 ht).tsum_eq
  have h2 := (hasSum_Z2Nz ht).tsum_eq
  show latTheta UpperHalfPlane.I t = ((1 + RH.E8Absorption.thetaP Q2 t : ℝ) : ℂ)
  have e : (1 + RH.E8Absorption.thetaP Q2 t : ℝ) = ∑' v : ℤ × ℤ, Real.exp (-π * N2 v * t) := by
    unfold RH.E8Absorption.thetaP
    rw [h1, h2]
    ring
  rw [e, latTheta, ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [latQ_eq]
  congr 2
  simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, N2]
  ring

/-- The mass over all the times of the holes, beyond the wall. -/
theorem mass_gas {s : ℂ} (hs : 1 < s.re) : HasMellin (fun y : ℝ => ((mY y : ℝ) : ℂ) - 1) s (2 * eisStar UpperHalfPlane.I s) := by
  have h := (latPair UpperHalfPlane.I).hasMellin (s := s) hs
  have e : ∀ y ∈ Ioi (0 : ℝ), ((mY y : ℝ) : ℂ) - 1 = (latPair UpperHalfPlane.I).f y - (latPair UpperHalfPlane.I).f₀ := fun y hy => by
    rw [mass_at_flat hy]
    rfl
  have k : 2 * eisStar UpperHalfPlane.I s = (latPair UpperHalfPlane.I).Λ s := by unfold eisStar; ring
  rw [k]
  refine ⟨h.1.congr_fun (fun y hy => ?_) measurableSet_Ioi, ?_⟩
  · simp only
    rw [e y hy]
  · rw [RH.BerryKeating.Theta.mellin_congr_pos (fun t ht => e t ht), h.2]

open RH.DLadder.Low in
/-- **The mass is the gas of the primes of `ℤ[i]`**: over all the times, `4 π^{−s} Γ(s) ζ(s) L(χ₄, s)`. -/
theorem mass_primon {s : ℂ} (hs : 1 < s.re) :
    2 * eisStar UpperHalfPlane.I s = 4 * (π : ℂ) ^ (-s) * Gamma s * (riemannZeta s * DirichletCharacter.LFunction chiC s) := by
  have k : 2 * eisStar UpperHalfPlane.I s = (latPair UpperHalfPlane.I).Λ s := by unfold eisStar; ring
  rw [k, mass_pair, Λ_Z2_eq_epstein hs, ZZ2_eq_zeta_vendored hs]
  ring

/-- **The silent tones of the mass.** With its two ends `1` and `1/y` taken off, a tone in which the mass of the holes is silent over all their times has `Re s = ½`. -/
theorem mass_silent {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : mellin (fun y : ℝ => ((mY y : ℝ) : ℂ) - 1 - ((y⁻¹ : ℝ) : ℂ)) s = 0) :
    s.re = 1 / 2 ∧ RH.GeneralSeat.Seat s := by
  have h := RH.BerryKeating.Theta.hasMellin_strip_vendored (latPair UpperHalfPlane.I) h0 h1
  have e : ∀ x : ℝ, 0 < x → ((mY x : ℝ) : ℂ) - 1 - ((x⁻¹ : ℝ) : ℂ) = (latPair UpperHalfPlane.I).f x - (latPair UpperHalfPlane.I).f₀ -
      ((latPair UpperHalfPlane.I).ε * ((x ^ (-(latPair UpperHalfPlane.I).k) : ℝ) : ℂ)) * (latPair UpperHalfPlane.I).g₀ := fun x hx => by
    show _ = latTheta UpperHalfPlane.I x - 1 - (1 * ((x ^ (-(1 : ℝ)) : ℝ) : ℂ)) * 1
    rw [Real.rpow_neg_one, one_mul, mul_one, mass_at_flat hx]
  rw [RH.BerryKeating.Theta.mellin_congr_pos e, h.2, mass_pair] at hz
  have g0 : RH.ShtukaRH.gaussLFun s = 0 := by
    rcases (RH.DLadder.Low.Λ_Z2_eq_zero_iff h0 h1).1 hz with k | k
    · exact mul_eq_zero.2 (Or.inl k)
    · exact mul_eq_zero.2 (Or.inr k)
  exact ⟨RH.ShtukaRH.gaussLFun_zero_strip h0 h1 g0, (RH.GeneralSeat.dchy_gaussian h0 h1 g0).1⟩

end RH.CornerWave

#print axioms RH.CornerWave.corners
#print axioms RH.CornerWave.waves_silent
#print axioms RH.CornerWave.scatter_even
#print axioms RH.CornerWave.crystal_at_round
#print axioms RH.CornerWave.crystal_wave
#print axioms RH.CornerWave.mass_at_flat
#print axioms RH.CornerWave.hole_mass
#print axioms RH.CornerWave.mass_gas
#print axioms RH.CornerWave.mass_primon
#print axioms RH.CornerWave.mass_silent
