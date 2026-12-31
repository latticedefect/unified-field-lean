import Vendor.Whole.Dec30.TreeStitch.NumberJoins2
import Vendor.Whole.Dec30.TreeStitch.IslandJoins
import Vendor.Whole.Dec24.JensenHyperbolic.Polya
import Vendor.Whole.Dec28.TrialityJoin.TrialityJoin
import Vendor.Whole.Dec29.GLnWaves.Join
import Vendor.Whole.Dec26.RootInputs.BornIsRamanujan

/-!
# Three folders joined through their theorems, not only their definitions

`NumberJoins2`, `IslandJoins` and `HoleJoins` joined `RH.JensenHyperbolic`, `RH.ThesisCh8` and `RH.TrialityJoin` to the tree
through their definitions (`WRR`, `hurw`, `SymCubeLift`), which the statement graph does not count. Here each folder's
theorems are used.

* `jensen_of_real_zeros`: **Jensen's theorem for every Laguerre–Pólya function of de Bruijn's kind.** For an even, real,
  entire function of small growth with only real zeros, every Jensen polynomial `Σ_j C(d, j) F^{(n+j)}(0) w^j` of its Taylor
  sequence is hyperbolic: no zero off the real line. From de Bruijn's strip theorem at width zero (`RH.DeBruijnStrip`,
  through `RH.TreeStitch.NumberJoins2.wrr_approx_of_real_zeros`) and JensenHyperbolic's two steps for `Ξ`
  (`tendsto_coeff_of_tendstoLocallyUniformly`, `jensen_ne_zero_of_approx`), which the tree had used only for `Ξ` under RH.
* `f4_of_ladder`, `ladder_root_system`: ym_gap's 24 Hurwitz units with their `1 + i` multiples are chapter 8's 48 roots of
  `F₄` (`RH.ThesisCh8.d4_eq`), and they form a root system (`RH.ThesisCh8.f4_root_system`).
* `symCubeLift_of_gln`, `ramanujanExponent_sixth_of_gln`: the triality input of `RH.TrialityJoin` follows from constantterm/gln's
  accepted theorems (`RH.GLnWaves.ramanujan_of_gln`, named here), and with it TrialityJoin's exponent `1/6`
  (`ramanujanExponent_sixth`).
-/

open Polynomial Filter

namespace RH.TreeStitch.LinksDef

-- grh-compact's port makes `Classical.decEq` a global instance; the `toFinset`s below use the standard one.
attribute [-instance] Classical.decEq Classical.propDecidable

open OAI.NumberTheory.HeckeWeil.E1 in
/-- **Every Jensen polynomial of an even, real, entire function of small growth with only real zeros is hyperbolic.** -/
theorem jensen_of_real_zeros {F : ℂ → ℂ} (hF : Entire F) (hs : SmallGrowth F) (h0 : F 0 ≠ 0)
    (heven : ∀ z, F (-z) = F z) (hreal : ∀ z, F ((starRingEnd ℂ) z) = (starRingEnd ℂ) (F z))
    (hzeros : ∀ z, F z = 0 → z.im = 0) (d n : ℕ) (hα0 : iteratedDeriv (n + d) F 0 ≠ 0) {w : ℂ} (hw : w.im ≠ 0) :
    ∑ j ∈ Finset.range (d + 1), (d.choose j : ℂ) * iteratedDeriv (n + j) F 0 * w ^ j ≠ 0 := by
  obtain ⟨Q, κ, hW, hT⟩ := RH.TreeStitch.NumberJoins2.wrr_approx_of_real_zeros hF hs h0 heven hreal hzeros
  exact RH.JensenHyperbolic.jensen_ne_zero_of_approx (fun N => C (κ N) * Q N) hW (fun k => iteratedDeriv k F 0)
    (fun k => RH.JensenHyperbolic.tendsto_coeff_of_tendstoLocallyUniformly hT k) d n hα0 hw

/-- **ym_gap's Hurwitz units and their `1 + i` multiples are the 48 roots of `F₄`.** -/
theorem f4_of_ladder :
    (YangMills.QuaternionLadder.hurwitzUnits.map RH.TreeStitch.IslandJoins.toF).toFinset ∪
      (YangMills.QuaternionLadder.hurwitzUnits.map RH.TreeStitch.IslandJoins.toF).toFinset.image
        (RH.ThesisCh8.dmul RH.ThesisCh8.onePlusI) = RH.ThesisCh8.f4 := by
  rw [← RH.TreeStitch.IslandJoins.hurw_eq, RH.ThesisCh8.d4_eq]
  rfl

/-- **They form a root system**: integer Cartan numbers and closure under every reflection. -/
theorem ladder_root_system :
    ∀ a ∈ (YangMills.QuaternionLadder.hurwitzUnits.map RH.TreeStitch.IslandJoins.toF).toFinset ∪
        (YangMills.QuaternionLadder.hurwitzUnits.map RH.TreeStitch.IslandJoins.toF).toFinset.image
          (RH.ThesisCh8.dmul RH.ThesisCh8.onePlusI),
      ∀ b ∈ RH.ThesisCh8.f4, (2 * RH.ThesisCh8.dot4 a b) % RH.ThesisCh8.nrm b = 0 := by
  rw [f4_of_ladder]
  exact fun a ha b hb => (RH.ThesisCh8.f4_root_system a ha b hb).1

/-- **The triality input from constantterm/gln's accepted theorems.** -/
theorem symCubeLift_of_gln (hE : RH.GLnWaves.EigenformSource) (hC : RH.GLnWaves.MaassCoefficients) :
    RH.TrialityJoin.SymCubeLift :=
  RH.ColeyProblems.symPowBorn_of_rp (RH.GLnWaves.ramanujan_of_gln hE hC) 3

/-- **TrialityJoin's exponent `1/6` on constantterm/gln's accepted theorems.** -/
theorem ramanujanExponent_sixth_of_gln (hE : RH.GLnWaves.EigenformSource) (hC : RH.GLnWaves.MaassCoefficients) :
    RH.ColeyProblems.RamanujanExponent (1 / 6) :=
  RH.TrialityJoin.ramanujanExponent_sixth (symCubeLift_of_gln hE hC)

end RH.TreeStitch.LinksDef

#print axioms RH.TreeStitch.LinksDef.jensen_of_real_zeros
#print axioms RH.TreeStitch.LinksDef.f4_of_ladder
#print axioms RH.TreeStitch.LinksDef.ladder_root_system
#print axioms RH.TreeStitch.LinksDef.symCubeLift_of_gln
#print axioms RH.TreeStitch.LinksDef.ramanujanExponent_sixth_of_gln
