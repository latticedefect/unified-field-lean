import Vendor.Whole.Dec24.LehmerClasses.TauThreeSevenG0
import Vendor.Whole.Dec24.LehmerClasses.TauThreeSevenG1
import Vendor.Whole.Dec24.LehmerClasses.TauThreeSevenG2
import Vendor.Whole.Dec24.LehmerClasses.TauThreeSevenG3
import Vendor.Whole.Dec24.LehmerClasses.TauThreeSevenG4

/-! # `3⁷`, last part: `θ⁴G − θ³G = Σ q_i g_i + 3⁷ R`, the congruence on coefficients, and `τ(p) = 0 ⇒ p ≡ −1 (mod 3⁷)`. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option maxRecDepth 200000

noncomputable section

namespace RH.LehmerClasses

open RH.RamanujanBlock (sZ tauZ)
open scoped ArithmeticFunction.sigma

set_option maxHeartbeats 0 in
/-- **`L (θ⁴G − θ³G) ∈ 3⁷ ℤ[[q]]`**, `L` prime to `3`. -/
theorem series_mod2187 : ∃ Q : PowerSeries ℤ, 4433641116224320000000000000 * (G3j 4 - G3j 3) = 2187 * Q := by
  obtain ⟨R0, hR0⟩ := gb0₃
  obtain ⟨R1, hR1⟩ := gb1₃
  obtain ⟨R2, hR2⟩ := gb2₃
  obtain ⟨R3, hR3⟩ := gb3₃
  obtain ⟨R4, hR4⟩ := gb4₃
  refine ⟨18532619865817657600000000000000 * Pj 0 * Xj 0 + 25945667812144720640000000000000 * Pj 0 * Yj 0
    + 7413047946327063040000000000000 * Pj 0 ^ 2 + 32418783841832227840000000000000 * Xj 0 * Yj 0
    + 11591754698368484640000000000000 * Xj 0 ^ 2 + 22706892976742854880000000000000 * Yj 0 ^ 2
    + 94503738739412163120960000000000000 * Pj 0 * Xj 0 * Yj 0 + 46923409718072277149760000000000000 * Pj 0 * Xj 0 ^ 2
    + 46845714591151562166080000000000000 * Pj 0 * Yj 0 ^ 2 + 30842331804700811274880000000000000 * Pj 0 ^ 2 * Xj 0
    + 30599563351740832408960000000000000 * Pj 0 ^ 2 * Yj 0 + 6680610433926805376000000000000000 * Pj 0 ^ 3
    + 72909122176778735848000000000000000 * Xj 0 * Yj 0 ^ 2 + 71889539897486210099200000000000000 * Xj 0 ^ 2 * Yj 0
    + 23609059138354411962240000000000000 * Xj 0 ^ 3 + 23804158855489193429248000000000000 * Yj 0 ^ 3
    + 6630518957081852778545600000000000000 * Pj 0 * Xj 0 * Yj 0 ^ 2
    + 26447215372022559730616000000000000000 * Pj 0 * Xj 0 ^ 2 * Yj 0
    + 18613497757385553187605440000000000000 * Pj 0 * Xj 0 ^ 3
    - 730514314158708575816320000000000000 * Pj 0 * Yj 0 ^ 3
    + 9136732013990255339304640000000000000 * Pj 0 ^ 2 * Xj 0 * Yj 0
    + 12656178460351931630885760000000000000 * Pj 0 ^ 2 * Xj 0 ^ 2
    + 312655937875022822080000000000000 * Pj 0 ^ 2 * Yj 0 ^ 2
    + 3386418103881735764761920000000000000 * Pj 0 ^ 3 * Xj 0 + 646183449685804093103040000000000000 * Pj 0 ^ 3 * Yj 0
    + 269272781720973432001600000000000000 * Pj 0 ^ 4 + 13540717107763342669332160000000000000 * Xj 0 ^ 2 * Yj 0 ^ 2
    + 20693801185159826905621440000000000000 * Xj 0 ^ 3 * Yj 0 + 9578216589868850828224320000000000000 * Xj 0 ^ 4
    + 13300923348672960000000000000 * Yj 0 ^ 4 + 4433641116224320000000000000 * Pj 0 * Xj 0 * Yj 0 ^ 3
    + 4433641116224320000000000000 * Pj 0 * Xj 0 ^ 2 * Yj 0 ^ 2
    - 632480068479283119498282880000000000000 * Pj 0 * Xj 0 ^ 3 * Yj 0
    + 980052703601018951306282880000000000000 * Pj 0 * Xj 0 ^ 4
    + 37188525706401133427883520000000000000 * Pj 0 ^ 2 * Xj 0 * Yj 0 ^ 2
    - 608016973364076083363716160000000000000 * Pj 0 ^ 2 * Xj 0 ^ 2 * Yj 0
    + 269129336596328256945856960000000000000 * Pj 0 ^ 2 * Xj 0 ^ 3
    + 8867282232448640000000000000 * Pj 0 ^ 2 * Yj 0 ^ 3
    - 169887271589514575736640000000000000000 * Pj 0 ^ 3 * Xj 0 * Yj 0
    - 93495783604141395559322240000000000000 * Pj 0 ^ 3 * Xj 0 ^ 2
    + 12887486474196122344075520000000000000 * Pj 0 ^ 3 * Yj 0 ^ 2
    - 49775564614926122564271680000000000000 * Pj 0 ^ 4 * Xj 0
    - 12171827992361034410853440000000000000 * Pj 0 ^ 4 * Yj 0 - 5147154442876298423130560000000000000 * Pj 0 ^ 5
    + 8867282232448640000000000000 * Xj 0 ^ 3 * Yj 0 ^ 2 + 4433641116224320000000000000 * Xj 0 ^ 4 * Yj 0
    + 761620624951035741987775680000000000000 * Xj 0 ^ 5 + 8867282232448640000000000000 * Pj 0 ^ 2 * Xj 0 ^ 3 * Yj 0
    + 4472989858485322771205248640000000000000 * Pj 0 ^ 2 * Xj 0 ^ 4
    - 268837307428894760246891200000000000000 * Pj 0 ^ 3 * Xj 0 ^ 2 * Yj 0
    + 6059371648512454186411136640000000000000 * Pj 0 ^ 3 * Xj 0 ^ 3
    + 4433641116224320000000000000 * Pj 0 ^ 3 * Yj 0 ^ 3
    - 188134578083708561799253760000000000000 * Pj 0 ^ 4 * Xj 0 * Yj 0
    + 2986603242097558906587564800000000000000 * Pj 0 ^ 4 * Xj 0 ^ 2
    - 3354361876608541664465600000000000000 * Pj 0 ^ 4 * Yj 0 ^ 2
    + 630872376164454974291822080000000000000 * Pj 0 ^ 5 * Xj 0
    - 35099726247333278113302720000000000000 * Pj 0 ^ 5 * Yj 0 + 47264701142886400127834880000000000000 * Pj 0 ^ 6
    + 4433641116224320000000000000 * Pj 0 ^ 3 * Xj 0 ^ 3 * Yj 0 + 8867282232448640000000000000 * Pj 0 ^ 3 * Xj 0 ^ 4
    + 8867282232448640000000000000 * Pj 0 ^ 4 * Xj 0 * Yj 0 ^ 2
    - 13300923348672960000000000000 * Pj 0 ^ 4 * Xj 0 ^ 2 * Yj 0
    - 627593226473768316318677120000000000000 * Pj 0 ^ 4 * Xj 0 ^ 3
    + 51830979448036822880246400000000000000 * Pj 0 ^ 5 * Xj 0 * Yj 0
    - 643731055849120188920850880000000000000 * Pj 0 ^ 5 * Xj 0 ^ 2
    + 8867282232448640000000000000 * Pj 0 ^ 5 * Yj 0 ^ 2 - 202152812678084633602036800000000000000 * Pj 0 ^ 6 * Xj 0
    + 18170409107885672204607040000000000000 * Pj 0 ^ 6 * Yj 0 - 18805168425542788905936320000000000000 * Pj 0 ^ 7
    + 8867282232448640000000000000 * Pj 0 ^ 4 * Xj 0 ^ 4 + 8867282232448640000000000000 * Pj 0 ^ 5 * Xj 0 * Yj 0 ^ 2
    - 8867282232448640000000000000 * Pj 0 ^ 5 * Xj 0 ^ 2 * Yj 0 + 8867282232448640000000000000 * Pj 0 ^ 5 * Xj 0 ^ 3
    - 13300923348672960000000000000 * Pj 0 ^ 6 * Xj 0 * Yj 0
    + 73336614167993604034326720000000000000 * Pj 0 ^ 6 * Xj 0 ^ 2
    + 46279438438055054297345280000000000000 * Pj 0 ^ 7 * Xj 0
    - 3527193950459246852424640000000000000 * Pj 0 ^ 7 * Yj 0 + 6102541504843719411956480000000000000 * Pj 0 ^ 8
    + 8867282232448640000000000000 * Pj 0 ^ 5 * Xj 0 ^ 4 + 8867282232448640000000000000 * Pj 0 ^ 7 * Xj 0 ^ 2
    + 9029853801116175333866560000000000000 * Pj 0 ^ 8 * Xj 0 + 3087071557609917891133120000000000000 * Pj 0 ^ 9
    - 213563881581764621107200000000000000 * Pj 0 ^ 10 + 109869760000 * (2 + 2 * Xj 0) * R1 + 109869760000 * (6 * Xj 0
    + 4 * Pj 0 * Xj 0 + 7 * Pj 0 ^ 2 + 7 * Xj 0 * Yj 0 + 7 * Yj 0 ^ 2 + 8 * Pj 0 ^ 2 * Xj 0 + 5 * Pj 0 ^ 2 * Yj 0
    + 4 * Pj 0 ^ 3 + 8 * Pj 0 ^ 3 * Xj 0 + 4 * Pj 0 ^ 3 * Yj 0 + 6 * Pj 0 ^ 4 * Xj 0 + 7 * Pj 0 ^ 5
    + 6 * Pj 0 ^ 5 * Xj 0 + Pj 0 ^ 6) * R2 + 109869760000 * (2 + Xj 0 + 2 * Yj 0 ^ 2 + 2 * Pj 0 * Xj 0 ^ 2
    + 2 * Pj 0 ^ 3 + 2 * Xj 0 ^ 3 + Pj 0 ^ 2 * Xj 0 ^ 2 + Pj 0 ^ 3 * Xj 0 ^ 2 + Pj 0 ^ 5 * Xj 0) * R3
    + 109869760000 * (2 + 2 * Pj 0 + Xj 0 + Yj 0 + Xj 0 * Yj 0 + Pj 0 * Xj 0 * Yj 0 + Pj 0 * Yj 0 ^ 2
    + 2 * Pj 0 ^ 2 * Yj 0 + Xj 0 ^ 2 * Yj 0 + Xj 0 ^ 3 + 2 * Pj 0 * Xj 0 ^ 3 + Pj 0 ^ 2 * Xj 0 ^ 2
    + 2 * Pj 0 ^ 3 * Yj 0 + Pj 0 ^ 3 * Xj 0 * Yj 0 + 2 * Pj 0 ^ 4 * Xj 0 + Pj 0 ^ 4 * Yj 0
    + Pj 0 ^ 4 * Xj 0 ^ 2) * R4, ?_⟩
  linear_combination 1 * nfG4₃ - 70 * nfG3₃ + 109869760000 * (2 + 2 * Xj 0) * hR1 + 109869760000 * (6 * Xj 0
    + 4 * Pj 0 * Xj 0 + 7 * Pj 0 ^ 2 + 7 * Xj 0 * Yj 0 + 7 * Yj 0 ^ 2 + 8 * Pj 0 ^ 2 * Xj 0 + 5 * Pj 0 ^ 2 * Yj 0
    + 4 * Pj 0 ^ 3 + 8 * Pj 0 ^ 3 * Xj 0 + 4 * Pj 0 ^ 3 * Yj 0 + 6 * Pj 0 ^ 4 * Xj 0 + 7 * Pj 0 ^ 5
    + 6 * Pj 0 ^ 5 * Xj 0 + Pj 0 ^ 6) * hR2 + 109869760000 * (2 + Xj 0 + 2 * Yj 0 ^ 2 + 2 * Pj 0 * Xj 0 ^ 2
    + 2 * Pj 0 ^ 3 + 2 * Xj 0 ^ 3 + Pj 0 ^ 2 * Xj 0 ^ 2 + Pj 0 ^ 3 * Xj 0 ^ 2 + Pj 0 ^ 5 * Xj 0) * hR3
    + 109869760000 * (2 + 2 * Pj 0 + Xj 0 + Yj 0 + Xj 0 * Yj 0 + Pj 0 * Xj 0 * Yj 0 + Pj 0 * Yj 0 ^ 2
    + 2 * Pj 0 ^ 2 * Yj 0 + Xj 0 ^ 2 * Yj 0 + Xj 0 ^ 3 + 2 * Pj 0 * Xj 0 ^ 3 + Pj 0 ^ 2 * Xj 0 ^ 2
    + 2 * Pj 0 ^ 3 * Yj 0 + Pj 0 ^ 3 * Xj 0 * Yj 0 + 2 * Pj 0 ^ 4 * Xj 0 + Pj 0 ^ 4 * Yj 0
    + Pj 0 ^ 4 * Xj 0 ^ 2) * hR4

/-- **`n³(n − 1)(τ(n) − F(n)) ≡ 0 (mod 2187)`** for every `n`. -/
theorem tauZ_mod2187 (n : ℕ) : (2187 : ℤ) ∣ ((n : ℤ) ^ 4 - (n : ℤ) ^ 3) * (tauZ n + 621 * σ 11 n - 711 * n * σ 9 n -
    193 * (n : ℤ) ^ 2 * σ 7 n + 3 * (n : ℤ) ^ 3 * σ 5 n - 288 * (n : ℤ) ^ 4 * σ 3 n + 567 * (n : ℤ) ^ 5 * σ 1 n) := by
  have h := dvd_of_series (m := 2187) (c := 4433641116224320000000000000) (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    series_mod2187 n
  have e : PowerSeries.coeff n (G3j 4 - G3j 3) = ((n : ℤ) ^ 4 - (n : ℤ) ^ 3) * (tauZ n + 621 * σ 11 n -
      711 * n * σ 9 n - 193 * (n : ℤ) ^ 2 * σ 7 n + 3 * (n : ℤ) ^ 3 * σ 5 n - 288 * (n : ℤ) ^ 4 * σ 3 n +
      567 * (n : ℤ) ^ 5 * σ 1 n) := by
    rw [map_sub, G3j, G3j, coeff_iterate_theta, coeff_iterate_theta, fG3, map_add, map_sub, map_add, map_sub, map_sub,
      map_add, coeff_deltaZ, RH.RamanujanBlock.coeff_ofNat_mul, RH.RamanujanBlock.coeff_ofNat_mul,
      RH.RamanujanBlock.coeff_ofNat_mul, RH.RamanujanBlock.coeff_ofNat_mul, RH.RamanujanBlock.coeff_ofNat_mul,
      RH.RamanujanBlock.coeff_ofNat_mul, coeff_theta_theta]
    simp only [Sj, Bj, Aj, Pj, coeff_iterate_theta, coeff_sZ]
    ring
  rwa [e] at h

/-- **`τ(p) ≡ F(p) (mod 2187)`** at every prime `p ≡ 2 (mod 3)`, with
`F(p) = −621(1 + p¹¹) + 711p(1 + p⁹) + 193p²(1 + p⁷) − 3p³(1 + p⁵) + 288p⁴(1 + p³) − 567p⁵(1 + p)`. -/
theorem tau_mod2187_prime {p : ℕ} (hp : p.Prime) (h3 : p % 3 = 2) :
    (2187 : ℤ) ∣ RH.Rank16Holonomy.tau p + (621 * (1 + (p : ℤ) ^ 11) - 711 * p * (1 + (p : ℤ) ^ 9) -
      193 * (p : ℤ) ^ 2 * (1 + (p : ℤ) ^ 7) + 3 * (p : ℤ) ^ 3 * (1 + (p : ℤ) ^ 5) -
      288 * (p : ℤ) ^ 4 * (1 + (p : ℤ) ^ 3) + 567 * (p : ℤ) ^ 5 * (1 + p)) := by
  rw [tau_eq_tauZ hp.pos]
  have h := tauZ_mod2187 p
  rw [RH.Rank24Ladder.sigma_prime hp, RH.Rank24Ladder.sigma_prime hp, RH.Rank24Ladder.sigma_prime hp,
    RH.Rank24Ladder.sigma_prime hp, RH.Rank24Ladder.sigma_prime hp, RH.Rank24Ladder.sigma_prime hp] at h
  push_cast at h
  have hu : IsCoprime (3 : ℤ) ((p : ℤ) ^ 4 - (p : ℤ) ^ 3) := by
    rw [Irreducible.coprime_iff_not_dvd Int.prime_three.irreducible]
    intro hd
    have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).2 hd
    push_cast at h'
    have hp3 : (p : ZMod 3) = 2 := by
      rw [← ZMod.natCast_mod, h3]
      rfl
    rw [hp3] at h'
    revert h'
    decide
  have hc : IsCoprime (2187 : ℤ) ((p : ℤ) ^ 4 - (p : ℤ) ^ 3) := by
    have := hu.pow_left (m := 7)
    norm_num at this
    exact this
  have h' := hc.dvd_of_dvd_mul_left h
  have key : ∀ a b : ℤ, a = b → (2187 : ℤ) ∣ b → (2187 : ℤ) ∣ a := fun a b hab hb => hab ▸ hb
  exact key _ _ (by ring) h'

set_option maxRecDepth 100000 in
attribute [local instance 2000] ZMod.decidableEq in
/-- The roots of `F(x)` in `ℤ/2187` with `x ≡ 2 (mod 3)`: only `−1`. -/
theorem zmod2187_root : ∀ x : ZMod 2187, x.val % 3 = 2 →
    621 * (1 + x ^ 11) - 711 * x * (1 + x ^ 9) - 193 * x ^ 2 * (1 + x ^ 7) + 3 * x ^ 3 * (1 + x ^ 5) -
      288 * x ^ 4 * (1 + x ^ 3) + 567 * x ^ 5 * (1 + x) = 0 → x.val = 2186 := by
  decide

/-- **`τ(p) = 0` forces `p ≡ −1 (mod 2187)`.** -/
theorem tau_zero_mod2187 {p : ℕ} (hp : p.Prime) (h0 : RH.Rank16Holonomy.tau p = 0) : p % 2187 = 2186 := by
  have h81 := tau_zero_mod81 hp h0
  have h3 : p % 3 = 2 := by omega
  have h := tau_mod2187_prime hp h3
  rw [h0, zero_add] at h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2187).2 (by exact_mod_cast h)
  push_cast at hz
  have hx : (p : ZMod 2187).val % 3 = 2 := by
    rw [ZMod.val_natCast]
    omega
  have := zmod2187_root _ hx (by linear_combination hz)
  rwa [ZMod.val_natCast] at this

end RH.LehmerClasses

