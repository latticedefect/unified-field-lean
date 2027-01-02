import Vendor.Whole.Jan01.CrystalMorph.Shtuka
import Vendor.Nov02.CascadeBridge
import Vendor.Whole.Dec14.Rank24Ladder.Rank24Ladder
import Vendor.Whole.Dec31.ThesisCh6.FrameworkAlpha
import Vendor.Whole.Dec31.AlphaNetwork.FromNetwork

/-!
# The compression from rank 32 down to `E₈`, and what the crystal and α meet on it

Tom, 2027-01-01: "yeah e8 is it, and we know e8, d16, d24, d32 all connected", "if you join at 32 you know its a
projection", "the compression from 32 down to e8".

**The ladder.** `RH.ShtukaFamily.Shtuka k` is the genus of rank `8k`. Going up eight ranks is compression read upwards,
and the tree has it at three levels:
* Galois: `R_{n+8} = (R_n ⊗ ε⁴) ⊕ (ε⁰ ⊕ ⋯ ⊕ ε³) ⊕ (ε^{n+3} ⊕ ⋯ ⊕ ε^{n+6})` (`photon_compress_character`,
  `photonCount_compress`);
* velocity: the photon's outer pair `(1, p^{n−2})` gains the boost `p⁸`, rapidity `4 log p`, by Einstein's rule
  (`RH.BoostRotation.velocity_up_eight`);
* theta: one more summand `E₈`, the theta series times `Θ_{E₈} = E₄` (`thetaE8MF_eq_E4_vendored`), whose coefficients count
  `E₈`'s vectors, `r(n) = 240 σ₃(n)` (`rE8_eq_vendored`); `Θ_{E₈ ⊕ E₈} = Θ_{E₈}² = E₈` with `r(n) = 480 σ₇(n)`
  (`thetaPairMF_eq_vendored`, `rPair_eq_vendored`); and from 24 to 32, `Θ_{BW₃₂} = Θ_{E₈} Θ_Λ − 240 E₄Δ`
  (`RH.Rank24Ladder.thetaBW_eq`): `Λ ⊕ E₈` with the 240 roots of `E₈` taken out.
Read downwards, 32 → 24 → 16 → 8 takes one `E₈` off at each step, and at rank 8 only the photon is left
(`RH.ShtukaFamily.rank8_only_photon`).

**§1 The crystal's step on the ladder.** The rank-`8k` photon has top exponent `8k − 2` and centre `4k − 1`
(`photon_exponents`). At the rung `q = p^{8k−2}` of its outer pair the crystal's step is `spd(p^{4k−1})`, the speed of the
centre mode (`photon_step`): the centre sits at `√q`, the Satake modulus of the outer pair. Compression adds `spd(p⁸)`
to the strength over 4 and `spd(p⁴)` to the step, by the Einstein rule that is the crystal's own recursion
(`step_is_speed`, join 970): `step_compress`.

**§2 The 240 at both ends.** The first coefficient of the compression factor `Θ_{E₈}` is `E₈`'s 240 roots
(`rE8_eq_vendored` at `n = 1`). The roots α's derivation averages over are that set (`roots_E8_card`, the
`e8RootsDbl` of `RH.OneLagrangian.alpha_chain`), and the base of α's digits is its size, read from `B₂(167)` as
`6σ₂ − 4H` (`RH.AlphaNetwork.baseNet_eq`, Ch. 6's `D4_167_eq_roots_E8`): `alpha_base_is_compression_roots`.

**§3 Ramanujan's band is the crystal's two roots.** For `q > 1`, with `f = stepOf (4 spd q) = spd √q`:
`|λ| ≤ 2√q` iff `(q − 1) f ≤ q + 1 − λ ≤ (q − 1)/f` (`band_is_crystal_roots`). The gap lies between `q − 1` times the
decaying root and `q − 1` times the growing one. At 167, `q = 2`: every cusp eigenvalue of `B₂(167)` has
`stepOf (4/3) ≤ 3 − λ ≤ 1/stepOf (4/3)` (`alpha_network_band`). The rank-24 and rank-32 gaps are such factors in pairs,
`(1 + q − t)(1 + q + t)` at `q = p¹¹`, `p¹⁵` (`RH.Rank24Ladder.gap24_ge_touch`, `RH.Rank32Node.gap_factor`), under the
touch for `Δ`, `E₄Δ`.

**Capstone.** `compression_to_e8`.

**What does not join.** §1 is algebra in `p`: no link of the crystal has strength `4 spd(p^{8k−2})`; the crystal's
own links sit at `q = 3, 2, 5/3` (`sS`, `|S|` of a sum of two centre phases). The rank-8 member has no cusp, so at
`E₈` there is no gap floor and no Ihara circle; what `E₈` passes to α is its 240 roots, which reach the network as the
count `6σ₂ − 4H` (a number equality in Ch. 6, not a map from the roots to the walks). The touch for `Δ` and `E₄Δ` is a
hypothesis wherever the floors at 24 and 32 are used (`DeligneBound`).

**Triviality check.** §1 and §3 are algebra; §2 is three named counts equal to 240. The content is in what is joined:
`Θ_{E₈} = E₄` (dimension one of `M₄`), the compression of the photon's Galois representation, `thetaBW_eq`, and the
α network's corner system.
-/

set_option autoImplicit false

noncomputable section

namespace RH.CrystalMorph

open Real

/-! ## 1. The crystal's step on the ladder -/

/-- The strength of the rung `q`: `s = 4 spd q` has `0 < s < 4` and `rung s = q`, for `q > 1`. -/
theorem rung_of_speed {q : ℝ} (hq : 1 < q) :
    0 < 4 * RH.PrimeSpeeds.spd q ∧ 4 * RH.PrimeSpeeds.spd q < 4 ∧ rung (4 * RH.PrimeSpeeds.spd q) = q := by
  have h1 : 0 < q + 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · unfold RH.PrimeSpeeds.spd; have : 0 < (q - 1) / (q + 1) := div_pos (by linarith) h1; linarith
  · unfold RH.PrimeSpeeds.spd; have : (q - 1) / (q + 1) < 1 := (div_lt_one h1).2 (by linarith)
    linarith
  · unfold rung RH.PrimeSpeeds.spd
    field_simp
    ring

/-- The step at the rung `q` is the speed of `√q`. -/
theorem step_of_speed {q : ℝ} (hq : 1 < q) : stepOf (4 * RH.PrimeSpeeds.spd q) = RH.PrimeSpeeds.spd (√q) := by
  obtain ⟨h0, h4, hr⟩ := rung_of_speed hq
  have := (step_is_speed h0 h4).2.1
  rwa [hr] at this

/-- **The exponents of the rank-`8k` photon**: its top exponent is `8k − 2`, its centre `4k − 1`. -/
theorem photon_exponents (k : ℕ) (hk : 1 ≤ k) :
    RH.ShtukaFamily.photonExps (8 * k) ⟨8 * k - 2, by omega⟩ = 8 * k - 2 ∧
      RH.ShtukaFamily.photonExps (8 * k) ⟨8 * k - 1, by omega⟩ = 4 * k - 1 := by
  constructor
  · simp only [RH.ShtukaFamily.photonExps]; rw [if_pos (by omega)]
  · simp only [RH.ShtukaFamily.photonExps]; rw [if_neg (by omega)]; omega

/-- `√(p^{8k−2}) = p^{4k−1}`. -/
theorem sqrt_outer {p : ℝ} (hp : 0 ≤ p) (k : ℕ) (hk : 1 ≤ k) : √(p ^ (8 * k - 2)) = p ^ (4 * k - 1) := by
  rw [show 8 * k - 2 = (4 * k - 1) * 2 by omega, pow_mul, Real.sqrt_sq (pow_nonneg hp _)]

/-- **The crystal's step at the rank-`8k` photon is the speed of its centre mode**: at the rung `q = p^{8k−2}` of the
outer pair, `stepOf (4 spd q) = spd (p^{4k−1})`. -/
theorem photon_step {p : ℝ} (hp : 1 < p) (k : ℕ) (hk : 1 ≤ k) :
    stepOf (4 * RH.PrimeSpeeds.spd (p ^ (8 * k - 2))) = RH.PrimeSpeeds.spd (p ^ (4 * k - 1)) := by
  have hq : 1 < p ^ (8 * k - 2) := one_lt_pow₀ hp (by omega)
  rw [step_of_speed hq, sqrt_outer (by linarith) k hk]

/-- **Compression carries the crystal's step by Einstein's rule.** From rank `8k` to `8(k + 1)` the strength over 4
gains `spd(p⁸)` and the step gains `spd(p⁴)`. -/
theorem step_compress {p : ℝ} (hp : 1 < p) (k : ℕ) (hk : 1 ≤ k) :
    RH.PrimeSpeeds.spd (p ^ (8 * (k + 1) - 2)) =
        (RH.PrimeSpeeds.spd (p ^ (8 * k - 2)) + RH.PrimeSpeeds.spd (p ^ 8)) /
          (1 + RH.PrimeSpeeds.spd (p ^ (8 * k - 2)) * RH.PrimeSpeeds.spd (p ^ 8)) ∧
      stepOf (4 * RH.PrimeSpeeds.spd (p ^ (8 * (k + 1) - 2))) =
        (stepOf (4 * RH.PrimeSpeeds.spd (p ^ (8 * k - 2))) + RH.PrimeSpeeds.spd (p ^ 4)) /
          (1 + stepOf (4 * RH.PrimeSpeeds.spd (p ^ (8 * k - 2))) * RH.PrimeSpeeds.spd (p ^ 4)) := by
  have hp0 : 0 < p := by linarith
  constructor
  · rw [← RH.PrimeSpeeds.spd_mul (pow_pos hp0 _) (pow_pos hp0 _), ← pow_add]
    congr 2; omega
  · rw [photon_step hp (k + 1) (by omega), photon_step hp k hk,
      ← RH.PrimeSpeeds.spd_mul (pow_pos hp0 _) (pow_pos hp0 _), ← pow_add]
    congr 2; omega

/-! ## 2. The 240 at both ends -/

/-- **The compression factor's first coefficient is α's base.** `Θ_{E₈} = E₄`, its `q¹` coefficient counts the 240 roots
of `E₈` (`r(1) = 240`), the root set of `RH.OneLagrangian.alpha_chain` has 240 elements, the base of α's digits read from
`B₂(167)` is `240`, and from rank 24 to rank 32 the extremal theta series is `Θ_{E₈} Θ_Λ` less those 240 roots. -/
theorem alpha_base_is_compression_roots :
    RH.CascadeBridge.D16Rung.thetaE8MF = ModularForm.E₄ ∧ RH.DLadder.rE8 1 = 240 ∧
      RH.Thesis.PackingE8.e8RootsDbl.card = 240 ∧ RH.AlphaNetwork.baseNet = 240 ∧
      6 * RH.Thesis.Framework.Constants.σ 2 - 4 * (RH.Thesis.Framework.Constants.H_167 : ℤ) = 240 ∧
      (⇑RH.LeechLock.ThetaBW : UpperHalfPlane → ℂ) =
        ⇑RH.CascadeBridge.D16Rung.thetaE8MF * ⇑RH.LeechLock.ThetaLeech - (240 : ℂ) • ⇑RH.LeechLock.f16 := by
  refine ⟨RH.CascadeBridge.D16Rung.thetaE8MF_eq_E4_vendored, ?_, RH.Thesis.Framework.Constants.roots_E8_card,
    RH.AlphaNetwork.baseNet_eq, RH.Thesis.Framework.Alpha.Ch6.D4_167_eq_roots_E8, ?_⟩
  · rw [RH.CascadeBridge.D16Rung.rE8_eq_vendored 1 le_rfl]; simp
  · rw [RH.CascadeBridge.D16Rung.thetaE8MF_eq_E4_vendored]; exact RH.Rank24Ladder.thetaBW_eq

/-! ## 3. Ramanujan's band is the crystal's two roots -/

/-- **Ramanujan's band in the crystal's roots**: for `q > 1` and `f = stepOf (4 spd q)`,
`|λ| ≤ 2√q` iff `(q − 1) f ≤ q + 1 − λ ≤ (q − 1)/f`. -/
theorem band_is_crystal_roots {q lam : ℝ} (hq : 1 < q) :
    |lam| ≤ 2 * √q ↔
      (q - 1) * stepOf (4 * RH.PrimeSpeeds.spd q) ≤ q + 1 - lam ∧
        q + 1 - lam ≤ (q - 1) / stepOf (4 * RH.PrimeSpeeds.spd q) := by
  have hs : 1 < √q := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hss : √q ^ 2 = q := sq_sqrt (by linarith)
  have hf : stepOf (4 * RH.PrimeSpeeds.spd q) = (√q - 1) / (√q + 1) := by
    rw [step_of_speed hq]; rfl
  have h1 : (q - 1) * stepOf (4 * RH.PrimeSpeeds.spd q) = q + 1 - 2 * √q := by
    rw [hf]; field_simp; linear_combination 2 * hss
  have h2 : (q - 1) / stepOf (4 * RH.PrimeSpeeds.spd q) = q + 1 + 2 * √q := by
    have hne : √q - 1 ≠ 0 := by linarith
    rw [hf, div_div_eq_mul_div, div_eq_iff hne]; linear_combination (-2) * hss
  rw [h1, h2, abs_le]
  constructor
  · rintro ⟨ha, hb⟩; constructor <;> linarith
  · rintro ⟨ha, hb⟩; constructor <;> linarith

/-- **At 167**: every cusp eigenvalue `λ` of `B₂(167)` has `stepOf (4/3) ≤ 3 − λ ≤ 1/stepOf (4/3)`. -/
theorem alpha_network_band {v : Fin 15 → ℝ} {lam : ℝ}
    (h : RH.GapSurvival.IsCuspEigen RH.Thesis.Framework.Brandt.B167 v lam) :
    stepOf (4 / 3) ≤ 3 - lam ∧ 3 - lam ≤ 1 / stepOf (4 / 3) := by
  have hR := RH.GapSurvival.ramanujan_two h
  have hb := (band_is_crystal_roots (q := 2) (lam := lam) (by norm_num)).1 hR
  have e : 4 * RH.PrimeSpeeds.spd (2 : ℝ) = 4 / 3 := by unfold RH.PrimeSpeeds.spd; norm_num
  rw [e] at hb
  norm_num at hb
  exact ⟨by linarith [hb.1], by rw [one_div]; linarith [hb.2]⟩

/-! ## Capstone -/

/-- **The compression from 32 down to `E₈`.** Going up eight ranks the photon count is `p⁴` times the last plus four modes
at each end; the crystal's step at the photon's outer rung gains `spd(p⁴)` by Einstein's rule; the theta series gains the
factor `Θ_{E₈} = E₄`, and from 24 to 32 the extremal series is `Θ_{E₈} Θ_Λ` less the 240 roots; those 240 roots are the
root set of α's derivation and the base of its digits read from `B₂(167)`; and at the bottom, rank 8, every Hecke
eigen-system is the photon. -/
theorem compression_to_e8 :
    (∀ k, 1 ≤ k → ∀ p : ℕ, RH.ShtukaFamily.photonCount (8 * (k + 1)) p =
      p ^ 4 * RH.ShtukaFamily.photonCount (8 * k) p + ∑ j ∈ Finset.range 4, p ^ j +
        ∑ j ∈ Finset.range 4, p ^ (8 * k + 3 + j)) ∧
    (∀ p : ℝ, 1 < p → ∀ k, 1 ≤ k →
      stepOf (4 * RH.PrimeSpeeds.spd (p ^ (8 * k - 2))) = RH.PrimeSpeeds.spd (p ^ (4 * k - 1)) ∧
      stepOf (4 * RH.PrimeSpeeds.spd (p ^ (8 * (k + 1) - 2))) =
        (stepOf (4 * RH.PrimeSpeeds.spd (p ^ (8 * k - 2))) + RH.PrimeSpeeds.spd (p ^ 4)) /
          (1 + stepOf (4 * RH.PrimeSpeeds.spd (p ^ (8 * k - 2))) * RH.PrimeSpeeds.spd (p ^ 4))) ∧
    RH.CascadeBridge.D16Rung.thetaE8MF = ModularForm.E₄ ∧
    (⇑RH.LeechLock.ThetaBW : UpperHalfPlane → ℂ) =
      ⇑RH.CascadeBridge.D16Rung.thetaE8MF * ⇑RH.LeechLock.ThetaLeech - (240 : ℂ) • ⇑RH.LeechLock.f16 ∧
    RH.DLadder.rE8 1 = 240 ∧ RH.Thesis.PackingE8.e8RootsDbl.card = 240 ∧ RH.AlphaNetwork.baseNet = 240 ∧
    (∀ f a, RH.GluedGenus.IsHeckeEigen RH.GluedGenus.rank8 f a → ∀ p, p.Prime →
      a p = RH.ShtukaFamily.photonCount 8 p) := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := alpha_base_is_compression_roots
  exact ⟨fun k hk p => RH.ShtukaFamily.photonCount_compress hk p,
    fun p hp k hk => ⟨photon_step hp k hk, (step_compress hp k hk).2⟩, h1, h6, h2, h3, h4,
    fun f a h p hp => RH.ShtukaFamily.rank8_only_photon h p hp⟩

end RH.CrystalMorph
