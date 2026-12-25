import Vendor.Whole.Dec24.LehmerClasses.EisensteinWeights
import Vendor.Whole.Dec18.TurokCmHartnollMp.EtaExpansion

/-!
# Ramanujan's congruences for `τ` modulo `27`, `25` and `7`, at every `n`

With `P = Σ σ₁(n) qⁿ`, `S₃`, `S₅`, … the divisor-sum series over `ℤ` (`RH.RamanujanBlock.sZ`) and `Δ = Σ τ(n) qⁿ`
(`deltaZ`), Ramanujan's three equations (`theta_e2Z`, `theta_e4Z`, `theta_e6Z`) read

* `6 θP = P − 12P² + 5S₃` (`rel_tP`),
* `30 θS₃ = 10S₃ − P − 240 P S₃ + 21 S₅` (`rel_tA`),
* `42 θS₅ = 21 S₅ + P − 504 P S₅ + 20 S₃ + 2400 S₃²` (`rel_tB`),

and `1728 Δ = (1 + 240 S₃)³ − (1 − 504 S₅)²` (`rel_D`), `S₇ = S₃ + 120 S₃²`, `11 S₉ = 21 S₅ − 10 S₃ + 5040 S₃S₅`.
Fermat's little theorem divisor by divisor gives `S_k = S_j + p W` over `ℤ` when `p − 1 ∣ k − j` (`sZ_fermat`).
Three polynomial identities (`cert27`, `cert25`, `cert7`, checked by `linear_combination` over any commutative ring)
then give, in `ℤ[[q]]`,

* `5 (Δ − θ²S₇) = 27 Q`, so **`τ(n) ≡ n² σ₇(n) (mod 27)`** (`tauZ_mod27`);
* `132 (Δ − θS₉) = 25 Q`, so **`τ(n) ≡ n σ₉(n) (mod 25)`** (`tauZ_mod25`);
* `60 (Δ − θS₃) = 7 Q`, so **`τ(n) ≡ n σ₃(n) (mod 7)`** (`tauZ_mod7`);

and the same for the record's `τ` at every prime (`tau_mod27_prime`, `tau_mod25_prime`, `tau_mod7_prime`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.LehmerClasses

open RH.RamanujanBlock (e4Z e6Z sZ tauZ)
open scoped ArithmeticFunction.sigma

/-! ## 1. Ramanujan's equations on the divisor sums -/

theorem coeff_sZ (k n : ℕ) : PowerSeries.coeff n (sZ k) = (σ k n : ℤ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sZ]
  · simp [sZ, hn.ne']

/-- `6 θP = P − 12P² + 5S₃`. -/
theorem rel_tP : 6 * theta (sZ 1) = sZ 1 - 12 * sZ 1 ^ 2 + 5 * sZ 3 := by
  have h := theta_e2Z
  rw [e2Z_eq', e4Z_eq'] at h
  simp only [theta_sub, theta_one, theta_ofNat_mul] at h
  exact cancel_ofNat 48 (by linear_combination -h)

/-- `30 θS₃ = 10S₃ − P − 240 P S₃ + 21 S₅`. -/
theorem rel_tA : 30 * theta (sZ 3) = 10 * sZ 3 - sZ 1 - 240 * sZ 1 * sZ 3 + 21 * sZ 5 := by
  have h := theta_e4Z
  rw [e2Z_eq', e4Z_eq', e6Z_eq'] at h
  simp only [theta_add, theta_one, theta_ofNat_mul] at h
  exact cancel_ofNat 24 (by linear_combination h)

/-- `42 θS₅ = 21 S₅ + P − 504 P S₅ + 20 S₃ + 2400 S₃²`. -/
theorem rel_tB : 42 * theta (sZ 5) = 21 * sZ 5 + sZ 1 - 504 * sZ 1 * sZ 5 + 20 * sZ 3 + 2400 * sZ 3 ^ 2 := by
  have h := theta_e6Z
  rw [e2Z_eq', e4Z_eq', e6Z_eq'] at h
  simp only [theta_sub, theta_one, theta_ofNat_mul] at h
  exact cancel_ofNat 24 (by linear_combination -h)

/-- `1728 Δ = (1 + 240 S₃)³ − (1 − 504 S₅)²`. -/
theorem rel_D : 1728 * deltaZ = (1 + 240 * sZ 3) ^ 3 - (1 - 504 * sZ 5) ^ 2 := by
  rw [deltaZ_spec, e4Z_eq', e6Z_eq']

/-- `θ` of `rel_tA`: `30 θ²S₃ = 10 θS₃ − θP − 240 (θP S₃ + P θS₃) + 21 θS₅`. -/
theorem rel_ttA : 30 * theta (theta (sZ 3)) = 10 * theta (sZ 3) - theta (sZ 1) -
    240 * (theta (sZ 1) * sZ 3 + sZ 1 * theta (sZ 3)) + 21 * theta (sZ 5) := by
  have h := congrArg theta rel_tA
  simp only [theta_add, theta_sub, theta_mul, theta_ofNat, zero_mul, zero_add] at h
  linear_combination h

/-- `θ` of `sZ9_eq`: `11 θS₉ = 21 θS₅ − 10 θS₃ + 5040 (θS₃ S₅ + S₃ θS₅)`. -/
theorem rel_tS9 : 11 * theta (sZ 9) = 21 * theta (sZ 5) - 10 * theta (sZ 3) +
    5040 * (theta (sZ 3) * sZ 5 + sZ 3 * theta (sZ 5)) := by
  have h := congrArg theta sZ9_eq
  simp only [theta_add, theta_sub, theta_mul, theta_ofNat, zero_mul, zero_add] at h
  linear_combination h

/-- `θ²S₇ = θ²S₃ + 240 (θS₃)² + 240 S₃ θ²S₃`. -/
theorem theta_theta_sZ7 : theta (theta (sZ 7)) =
    theta (theta (sZ 3)) + 240 * theta (sZ 3) ^ 2 + 240 * sZ 3 * theta (theta (sZ 3)) := by
  have h0 : theta (0 : PowerSeries ℤ) = 0 := by ext; simp
  rw [sZ7_eq]
  simp only [theta_add, theta_mul, theta_sq, theta_ofNat, h0]
  ring

/-! ## 2. Fermat divisor by divisor -/

theorem pow_eq_pow_zmod (p : ℕ) [Fact p.Prime] {k j : ℕ} (hj : 1 ≤ j) (hk : j ≤ k) (hd : (p - 1) ∣ k - j)
    (x : ZMod p) : x ^ k = x ^ j := by
  obtain ⟨t, ht⟩ := hd
  have hk' : k = j + (p - 1) * t := by omega
  subst hk'
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow (by omega), zero_pow (by omega)]
  · rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]

theorem dvd_sigma_sub (p : ℕ) [Fact p.Prime] {k j : ℕ} (hj : 1 ≤ j) (hk : j ≤ k) (hd : (p - 1) ∣ k - j)
    (n : ℕ) : (p : ℤ) ∣ (σ k n : ℤ) - σ j n := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  simp only [ArithmeticFunction.sigma_apply, Nat.cast_sum, Nat.cast_pow]
  rw [sub_eq_zero]
  exact Finset.sum_congr rfl fun d _ => pow_eq_pow_zmod p hj hk hd _

/-- **Fermat on the divisor sums**: `S_k = S_j + p W` over `ℤ` when `p − 1 ∣ k − j`, `1 ≤ j ≤ k`. -/
theorem sZ_fermat (p : ℕ) [Fact p.Prime] {k j : ℕ} (hj : 1 ≤ j) (hk : j ≤ k) (hd : (p - 1) ∣ k - j) :
    ∃ W : PowerSeries ℤ, sZ k = sZ j + (p : PowerSeries ℤ) * W := by
  refine ⟨PowerSeries.mk fun n => PowerSeries.coeff n (sZ k - sZ j) / p, ?_⟩
  ext n
  rw [map_add, ← map_natCast PowerSeries.C p, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
  have hdvd : (p : ℤ) ∣ PowerSeries.coeff n (sZ k - sZ j) := by
    rw [map_sub, coeff_sZ, coeff_sZ]
    exact dvd_sigma_sub p hj hk hd n
  rw [Int.mul_ediv_cancel' hdvd, map_sub]
  ring

/-! ## 3. Three polynomial certificates -/

/-- The certificate for `27`: `5 (Δ − θ²S₇) = 27 Q` from Ramanujan's equations and `S₃ = P + 3W`, `S₅ = P + 3V`. -/
theorem cert27 {R : Type*} [CommRing R] (ttA tA tP tB D A B P W V : R)
    (h2d : 30 * ttA = 10 * tA - tP - 240 * (tP * A + P * tA) + 21 * tB)
    (h1 : 6 * tP = P - 12 * P ^ 2 + 5 * A)
    (h2 : 30 * tA = 10 * A - P - 240 * P * A + 21 * B)
    (h3 : 42 * tB = 21 * B + P - 504 * P * B + 20 * A + 2400 * A ^ 2)
    (h4 : 1728 * D = (1 + 240 * A) ^ 3 - (1 - 504 * B) ^ 2)
    (hW : A = P + 3 * W) (hV : B = P + 3 * V) :
    8640 * (5 * (D - (ttA + 240 * tA ^ 2 + 240 * A * ttA)) - 27 * (-6400 * P ^ 4 - 38400 * P ^ 3 * W +
      1600 * P ^ 3 - 57600 * P ^ 2 * W ^ 2 + 6400 * P ^ 2 * W + 3360 * P ^ 2 * V - 100 * P ^ 2 +
      4800 * P * W ^ 2 + 10080 * P * W * V - 200 * P * W - 420 * P * V - 100 * W ^ 2 - 420 * W * V -
      441 * V ^ 2)) = 0 := by
  linear_combination (-345600 * P - 1036800 * W - 1440) * h2d + (13824000 * P ^ 2 + 82944000 * P * W +
    115200 * P + 124416000 * W ^ 2 + 345600 * W + 240) * h1 + (-345600 * tA + 5529600 * P ^ 2 +
    16588800 * P * W - 449280 * P - 691200 * W - 725760 * V - 480) * h2 + (-172800 * P - 518400 * W - 720) * h3 +
    (25) * h4 + (-10368000 * ttA + 82944000 * tA * P - 3456000 * tA + 82944000 * tP * P + 248832000 * tP * W +
    345600 * tP + 345600000 * A ^ 2 - 69120000 * A * P - 207360000 * A * W + 2592000 * A - 1327104000 * P ^ 3 -
    3981312000 * P ^ 2 * W + 163123200 * P ^ 2 + 331776000 * P * W + 174182400 * P * V - 4665600 * P -
    7776000 * W - 7257600 * V) * hW + (-7257600 * tA - 6350400 * B + 203212800 * P ^ 2 + 609638400 * P * W -
    19051200 * P - 25401600 * W - 34292160 * V) * hV

/-- The certificate for `25`: `132 (Δ − θS₉) = 25 Q` from Ramanujan's equations and `S₅ = P + 5W`. -/
theorem cert25 {R : Type*} [CommRing R] (tS9 tA tB D A B P W : R)
    (h9d : 11 * tS9 = 21 * tB - 10 * tA + 5040 * (tA * B + A * tB))
    (h2 : 30 * tA = 10 * A - P - 240 * P * A + 21 * B)
    (h3 : 42 * tB = 21 * B + P - 504 * P * B + 20 * A + 2400 * A ^ 2)
    (h4 : 1728 * D = (1 + 240 * A) ^ 3 - (1 - 504 * B) ^ 2)
    (hW : B = P + 5 * W) :
    19008 * (132 * (D - tS9) - 25 * (-96000 * A ^ 3 - 1200 * A ^ 2 + 48384 * A * P ^ 2 + 241920 * A * P * W -
      2112 * A * P - 10080 * A * W - A - 2268 * P ^ 2 - 23688 * P * W + P - 61740 * W ^ 2 + 7 * W)) = 0 := by
  linear_combination (-228096) * h9d + (-38320128 * P - 191600640 * W + 76032) * h2 +
    (-27371520 * A - 114048) * h3 + (1452) * h4 + (-1149603840 * tA - 368831232 * B + 13795246080 * A * P -
    574801920 * A - 1116073728 * P - 5867769600 * W + 665280) * hW

/-- The certificate for `7`: `60 (Δ − θS₃) = 7 Q` from Ramanujan's equations, `S₇ = S₃ + 120 S₃²` and `S₇ = P + 7W`. -/
theorem cert7 {R : Type*} [CommRing R] (tA D S7 A B P W : R)
    (h2 : 30 * tA = 10 * A - P - 240 * P * A + 21 * B)
    (h4 : 1728 * D = (1 + 240 * A) ^ 3 - (1 - 504 * B) ^ 2)
    (h7 : S7 = A + 120 * A ^ 2) (hW : S7 = P + 7 * W) :
    8640 * (60 * (D - tA) - 7 * (-1260 * B ^ 2 - B + 76800 * A ^ 3 + 960 * A ^ 2 - 480 * A * W + A - 2 * W)) =
      0 := by
  linear_combination (-17280) * h2 + (300) * h4 + (4147200 * A + 17280) * h7 + (-4147200 * A - 17280) * hW

/-! ## 4. The congruences in `ℤ[[q]]` and on coefficients -/

instance fact_prime_three : Fact (Nat.Prime 3) := ⟨by norm_num⟩
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

theorem cancel_mul_eq_zero (k : ℕ) [k.AtLeastTwo] {x : PowerSeries ℤ}
    (h : (OfNat.ofNat k : PowerSeries ℤ) * x = 0) : x = 0 :=
  (mul_eq_zero.1 h).resolve_left (ofNat_ne_zero_ps k)

/-- **`5 (Δ − θ²S₇) ∈ 27 ℤ[[q]]`.** -/
theorem series_mod27 : ∃ Q : PowerSeries ℤ, 5 * (deltaZ - theta (theta (sZ 7))) = 27 * Q := by
  obtain ⟨W, hW⟩ := sZ_fermat 3 (k := 3) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨V, hV⟩ := sZ_fermat 3 (k := 5) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hW hV
  have h := cert27 _ _ _ _ _ _ _ _ _ _ rel_ttA rel_tP rel_tA rel_tB rel_D hW hV
  rw [theta_theta_sZ7]
  exact ⟨_, sub_eq_zero.1 (cancel_mul_eq_zero 8640 h)⟩

/-- **`132 (Δ − θS₉) ∈ 25 ℤ[[q]]`.** -/
theorem series_mod25 : ∃ Q : PowerSeries ℤ, 132 * (deltaZ - theta (sZ 9)) = 25 * Q := by
  obtain ⟨W, hW⟩ := sZ_fermat 5 (k := 5) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hW
  have h := cert25 _ _ _ _ _ _ _ _ rel_tS9 rel_tA rel_tB rel_D hW
  exact ⟨_, sub_eq_zero.1 (cancel_mul_eq_zero 19008 h)⟩

/-- **`60 (Δ − θS₃) ∈ 7 ℤ[[q]]`.** -/
theorem series_mod7 : ∃ Q : PowerSeries ℤ, 60 * (deltaZ - theta (sZ 3)) = 7 * Q := by
  obtain ⟨W, hW⟩ := sZ_fermat 7 (k := 7) (j := 1) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hW
  have h := cert7 _ _ _ _ _ _ _ rel_tA rel_D sZ7_eq hW
  exact ⟨_, sub_eq_zero.1 (cancel_mul_eq_zero 8640 h)⟩

theorem dvd_of_series {m c : ℕ} [m.AtLeastTwo] [c.AtLeastTwo] (hcop : IsCoprime (m : ℤ) (c : ℤ))
    {F : PowerSeries ℤ} (hF : ∃ Q : PowerSeries ℤ, (OfNat.ofNat c : PowerSeries ℤ) * F = OfNat.ofNat m * Q)
    (n : ℕ) : (m : ℤ) ∣ PowerSeries.coeff n F := by
  obtain ⟨Q, hQ⟩ := hF
  have h := congrArg (PowerSeries.coeff n) hQ
  rw [RH.RamanujanBlock.coeff_ofNat_mul, RH.RamanujanBlock.coeff_ofNat_mul] at h
  have h' : (m : ℤ) ∣ (c : ℤ) * PowerSeries.coeff n F := ⟨PowerSeries.coeff n Q, by exact_mod_cast h⟩
  exact hcop.dvd_of_dvd_mul_left h'

/-- **Ramanujan's congruence modulo 27**: `τ(n) ≡ n² σ₇(n) (mod 27)` for every `n`. -/
theorem tauZ_mod27 (n : ℕ) : (27 : ℤ) ∣ tauZ n - (n : ℤ) ^ 2 * σ 7 n := by
  have h := dvd_of_series (m := 27) (c := 5) (by norm_num [Int.isCoprime_iff_gcd_eq_one]) series_mod27 n
  rwa [map_sub, coeff_deltaZ, coeff_theta_theta, coeff_sZ] at h

/-- **Ramanujan's congruence modulo 25**: `τ(n) ≡ n σ₉(n) (mod 25)` for every `n`. -/
theorem tauZ_mod25 (n : ℕ) : (25 : ℤ) ∣ tauZ n - (n : ℤ) * σ 9 n := by
  have h := dvd_of_series (m := 25) (c := 132) (by norm_num [Int.isCoprime_iff_gcd_eq_one]) series_mod25 n
  rwa [map_sub, coeff_deltaZ, coeff_theta, coeff_sZ] at h

/-- **Ramanujan's congruence modulo 7**: `τ(n) ≡ n σ₃(n) (mod 7)` for every `n`. -/
theorem tauZ_mod7 (n : ℕ) : (7 : ℤ) ∣ tauZ n - (n : ℤ) * σ 3 n := by
  have h := dvd_of_series (m := 7) (c := 60) (by norm_num [Int.isCoprime_iff_gcd_eq_one]) series_mod7 n
  rwa [map_sub, coeff_deltaZ, coeff_theta, coeff_sZ] at h

/-! ## 5. The record's `τ` at a prime -/

/-- The record's `τ` (`RH.Rank16Holonomy.tau`, the coefficients of `q ∏ (1 − qᵏ)²⁴`) is `tauZ` at every `n ≥ 1`
(`RH.EtaExpansion.tauLink`, `RH.RamanujanBlock.tau_eq_tauZ`). -/
theorem tau_eq_tauZ {n : ℕ} (hn : 0 < n) : RH.Rank16Holonomy.tau n = tauZ n := by
  have := (RH.EtaExpansion.tauLink n hn).trans (RH.RamanujanBlock.tau_eq_tauZ n)
  exact_mod_cast this

/-- **`τ(p) ≡ p² (1 + p⁷) (mod 27)`** at every prime. -/
theorem tau_mod27_prime {p : ℕ} (hp : p.Prime) :
    (27 : ℤ) ∣ RH.Rank16Holonomy.tau p - (p : ℤ) ^ 2 * (1 + (p : ℤ) ^ 7) := by
  rw [tau_eq_tauZ hp.pos]
  have h := tauZ_mod27 p
  rw [RH.Rank24Ladder.sigma_prime hp] at h
  exact_mod_cast h

/-- **`τ(p) ≡ p (1 + p⁹) (mod 25)`** at every prime. -/
theorem tau_mod25_prime {p : ℕ} (hp : p.Prime) :
    (25 : ℤ) ∣ RH.Rank16Holonomy.tau p - (p : ℤ) * (1 + (p : ℤ) ^ 9) := by
  rw [tau_eq_tauZ hp.pos]
  have h := tauZ_mod25 p
  rw [RH.Rank24Ladder.sigma_prime hp] at h
  exact_mod_cast h

/-- **`τ(p) ≡ p (1 + p³) (mod 7)`** at every prime. -/
theorem tau_mod7_prime {p : ℕ} (hp : p.Prime) :
    (7 : ℤ) ∣ RH.Rank16Holonomy.tau p - (p : ℤ) * (1 + (p : ℤ) ^ 3) := by
  rw [tau_eq_tauZ hp.pos]
  have h := tauZ_mod7 p
  rw [RH.Rank24Ladder.sigma_prime hp] at h
  exact_mod_cast h

end RH.LehmerClasses
