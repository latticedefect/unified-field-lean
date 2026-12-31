import Vendor.Whole.Dec29.TowerShape.Proved
import Vendor.Whole.Dec24.DeBruijnStrip.EvenHadamard
import Vendor.Whole.Dec24.JensenHyperbolic.RealRooted
import Vendor.Whole.Nov03.FillDeBruijn

/-!
# Deuring's exact count over every `𝔽_{pⁿ}`, and de Bruijn's strip at width zero as Laguerre–Pólya

* `deuringExactQ`: the number of short Weierstrass models over `𝔽_{pⁿ}` with trace `t` prime to `p` is
  `(pⁿ − 1)/2 · H(4pⁿ − t²)`, every prime `p ≥ 5`, every `n ≥ 1`. It is proved inside `RH.TowerShape.towerLefschetz_of_inputs`
  (the `hexact` step) and was never exported: `RH.DeuringQ` states only the upper bound, `RH.DeuringCount` only `𝔽_p`.
  Here it stands as a theorem, fed with the inputs `RH.TowerShape.towerLefschetz` uses (`RH.DeuringQ.deuringUpperQ`,
  `RH.SupersingularQ`).
* `wrr_of_stripApprox_zero`, `wrr_approx_of_real_zeros`: de Bruijn's strip theorem at width `δ = 0`
  (`RH.DeBruijnStrip.stripApprox_of_even`, Dec24) is a Laguerre–Pólya statement in JensenHyperbolic's terms
  (`RH.JensenHyperbolic.WRR`, Dec24): an even, real, entire function of small growth with only real zeros is a locally
  uniform limit of polynomials with only real roots. The two Dec24 folders never met.
* `stripApprox_copies`: the record holds `StripApprox` twice, in `RH.Plans.FillDeBruijn` (Nov03) and in the generated
  `RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn` (Definitions); they are one definition.
-/

set_option autoImplicit false

open Finset RH.WeilES RH.LefschetzTau RH.TowerCancellation RH.TowerShape

namespace RH.TreeStitch.NumberJoins2

/-- **Deuring's count by trace over every `𝔽_{pⁿ}`, exact**: `#{models with trace t} = (pⁿ − 1)/2 · H(4pⁿ − t²)` for every
trace `t` prime to `p` with `t² < 4pⁿ`. -/
theorem deuringExactQ (p : ℕ) [Fact p.Prime] (h5 : 5 ≤ p) (n : ℕ) (hn : 1 ≤ n) :
    ∀ t : ℤ, ¬ (p : ℤ) ∣ t → t ^ 2 < 4 * (p : ℤ) ^ n →
      ((models p n t).card : ℚ) = ((p : ℚ) ^ n - 1) / 2 * hurwitzH (4 * ((p ^ n : ℕ) : ℤ) - t ^ 2).toNat := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hU := RH.DeuringQ.deuringUpperQ (p := p) (k := n) h5 (by omega)
  rcases Nat.even_or_odd n with he | ho
  · have hn2 : 2 ≤ n := by obtain ⟨j, rfl⟩ := he; omega
    exact exact_of_mass p n h5 hn (dp p) hU (RH.SupersingularQ.ss_sum_even_le p n h5 hn he)
      (ord_zero_even p h5 (hKH_level p) hn2 he)
  · have hD := RH.DeuringCount.deuringCount_proved (p := p) h5
    have h0 : ((modelsWithTrace p 0).card : ℚ) = ((p : ℚ) - 1) / 2 * hurwitzH (4 * p) := by
      have := hD 0 ((mem_hasseRange p 0).2 (by positivity))
      rw [this]
      congr 2
    have hM : ∑ t ∈ (hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t), ((models p n t).card : ℚ) ≤
        ((p : ℚ) ^ n - 1) * (hurwitzH (4 * p) / 2) := by
      have h := RH.SupersingularQ.ss_sum_odd p n h5 (by obtain ⟨j, rfl⟩ := ho; omega) ho
      rw [h0] at h
      have hp0 : (p : ℚ) - 1 ≠ 0 := by linarith
      have : ∑ t ∈ (hrc (p ^ n)).filter (fun t => (p : ℤ) ∣ t), ((models p n t).card : ℚ) =
          ((p : ℚ) ^ n - 1) * (hurwitzH (4 * p) / 2) := by
        field_simp at h ⊢
        linear_combination h
      exact this.le
    exact exact_of_mass p n h5 hn (hurwitzH (4 * p) / 2) hU hM
      (by rw [ord_zero_odd p h5 (hKH_level p) ho]; ring)

open Polynomial Filter

/-- **De Bruijn's strip at width zero is Laguerre–Pólya**: approximants whose zeros have `|Im| ≤ 0` are, scaled, polynomials
with only real roots in JensenHyperbolic's sense, converging to the same limit. -/
theorem wrr_of_stripApprox_zero {F : ℂ → ℂ} (h : RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.StripApprox F 0) :
    ∃ (Q : ℕ → ℂ[X]) (κ : ℕ → ℂ), (∀ n, RH.JensenHyperbolic.WRR (C (κ n) * Q n)) ∧
      TendstoLocallyUniformly (fun n z => (C (κ n) * Q n).eval z) F atTop := by
  obtain ⟨Q, κ, hQ, hT⟩ := h
  refine ⟨Q, κ, fun n z hz h0 => ?_, ?_⟩
  · exfalso
    obtain ⟨-, -, hκ, hr⟩ := hQ n
    rw [eval_mul, eval_C] at h0
    exact hz (abs_nonpos_iff.1 (hr z ((mul_eq_zero.1 h0).resolve_left hκ)))
  · simpa only [eval_mul, eval_C] using hT

open OAI.NumberTheory.HeckeWeil.E1 in
/-- **An even, real, entire function of small growth with only real zeros is a locally uniform limit of polynomials with only
real roots**: de Bruijn's strip theorem (`RH.DeBruijnStrip.stripApprox_of_even`) at width zero, read in JensenHyperbolic's
terms. -/
theorem wrr_approx_of_real_zeros {F : ℂ → ℂ} (hF : Entire F) (hs : SmallGrowth F) (h0 : F 0 ≠ 0)
    (heven : ∀ z, F (-z) = F z) (hreal : ∀ z, F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z))
    (hzeros : ∀ z, F z = 0 → z.im = 0) :
    ∃ (Q : ℕ → ℂ[X]) (κ : ℕ → ℂ), (∀ n, RH.JensenHyperbolic.WRR (C (κ n) * Q n)) ∧
      TendstoLocallyUniformly (fun n z => (C (κ n) * Q n).eval z) F atTop :=
  wrr_of_stripApprox_zero (RH.DeBruijnStrip.stripApprox_of_even hF hs h0 heven hreal fun z hz => by simp [hzeros z hz])

/-- **The two `StripApprox` of the record are one definition.** -/
theorem stripApprox_copies :
    @RH.Plans.FillDeBruijn.StripApprox = @RH.Hammer.DeBruijnWired.RH.Plans.FillDeBruijn.StripApprox := rfl

end RH.TreeStitch.NumberJoins2

#print axioms RH.TreeStitch.NumberJoins2.deuringExactQ
#print axioms RH.TreeStitch.NumberJoins2.wrr_of_stripApprox_zero
#print axioms RH.TreeStitch.NumberJoins2.wrr_approx_of_real_zeros
#print axioms RH.TreeStitch.NumberJoins2.stripApprox_copies
