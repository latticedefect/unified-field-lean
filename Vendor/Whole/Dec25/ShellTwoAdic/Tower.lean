import Mathlib
import Vendor.Whole.Dec25.ShellTwoAdic.Sheets
import Vendor.Whole.Dec24.GolayTheta.GolayTheta
import Vendor.Whole.Dec24.LehmerClasses.TauKolberg

/-!
# Kolberg's tower from the Leech shells, and the octad count as a divisor sum

Tom, 2026-12-25: "prove the shell counts 2-adic route too".

**The join (`octad_divisor_sum`).** Let `C(n)` be the octad count (`RH.ShellTwoAdic.octad`). At every odd `n`,

  `600 · C(n) ≡ 505 σ₁₁(n) + 266 n σ₉(n) + 199 n² σ₇(n) + 636 n³ σ₅(n) + 967 n⁴ σ₃(n) − 525 n⁵ σ₁(n)  (mod 2¹¹)`.

Neither route gives this alone. The lattice route gives `τ ≡ σ₁₁ − 600 C (mod 2¹¹)` and knows no divisor sums beyond `σ₁₁`.
The certificate route (`RH.LehmerClasses.tauZ_mod2048`) gives `τ ≡ F (mod 2¹¹)` and knows nothing of lattices. Together
they say that the number of vectors of `ℤ²⁴` of norm `4n` that are odd exactly on one octad is, mod `2⁸`, a divisor sum.
Read on `n ≡ 1 (mod 8)`, where the octads vanish mod `2⁸`, it is the pure divisor-sum congruence
`divisor_sum_mod2048_one` (`F(n) ≡ σ₁₁(n) (mod 2¹¹)` there). On `n ≡ 7 (mod 8)`, with `RH.LehmerClasses.kolberg705`,
Kolberg's residue reads back into the octad count: `256 ∣ 75 C(n) + 88 σ₁₁(n)` (`kolberg705_octad`).

**The lattice route.** `golayShell n` counts the Leech vectors of norm `2n` (the two sheets of `RH.TwoSheets`), and
`691 · golayShell n = 65520 (σ₁₁(n) − τ(n))` (`golayShell_int`, from `RH.GolayTheta.golayShell_sigma`). Since
`65520 = 2⁴ · 4095`, `τ ≡ σ₁₁ (mod 2ʲ)` at `n` is `2^{j+4} ∣ golayShell n`. The sheets (`RH.ShellTwoAdic.golayShell_sheets`)
give `golayShell n = 759 · 2⁷ · C(n) + 2¹⁵ rest(n) + 2¹² R(n)` with `8 ∣ R(n)`, so

* **`golayShell_octad`**: `2¹⁵ ∣ golayShell n − 759 · 2⁷ · C(n)` at odd `n`;
* **`tau_octad_mod2048`**: `τ(n) ≡ σ₁₁(n) − 600 C(n) (mod 2¹¹)` at odd `n` (`600 = 8 · (691 · 759 / 4095 mod 2⁸)`);
* with `2⁵, 2⁶, 2⁷, 2⁸ ∣ C(n)` (`RH.ShellTwoAdic.octad_dvd_32` …): **Kolberg's tower**, the exact power of 2 to which
  `τ ≡ σ₁₁` on each odd class,

| | `n` | lattice | `τ ≡ σ₁₁ (mod)` | attained at |
|---|---|---|---|---|
| `tau_sigma_mod256` | odd | `2¹² ∣ golayShell n` | `2⁸` | `n = 3` |
| `tau_sigma_mod512` | `1, 5, 7 (mod 8)` | `2¹³` | `2⁹` | `n = 7` |
| `tau_sigma_mod1024` | `1 (mod 4)` | `2¹⁴` | `2¹⁰` | `n = 5` |
| `tau_sigma_mod2048` | `1 (mod 8)` | `2¹⁵` | `2¹¹` | `n = 9` |

  The last column is `golayShell_sharp` and `tau_sigma_sharp`: the shells `16773120`, `187489935360`, `4629381120`,
  `2975551488000` at `n = 3, 7, 5, 9` (`RH.GolayTheta.golayShell_leechc`, `RH.ShtukaThree.leechc_values`) have exactly
  `2¹², 2¹³, 2¹⁴, 2¹⁵`.
* **`mod128_two_routes`**: the certificate's `RH.LehmerClasses.tauZ_mod128` (`2⁷ ∣ n⁷(τ − σ₁₁)`) and the lattice's
  `tauZ_mod128_of_shells` state the same congruence at odd `n`; the lattice proves one bit more (`2⁸`).
* **`kolberg705_iff_shells`**: `Kolberg705 ↔ 2¹⁸ ∣ 691 · golayShell n + 65520 · 704 · σ₁₁(n)` on `n ≡ 7 (mod 8)`.

**Where the lattice route stops.** Every bit above is a vanishing: a set of vectors that is empty for 2-adic reasons
(`RH.ShellTwoAdic.Series`). Kolberg's multipliers `1217, 1537, 705` are residues, not vanishings: mod `2¹¹` they read
`75 C(n) ≡ −k σ₁₁(n) (mod 2⁸)` with `k = 152, 192, 88` on `n ≡ 3, 5, 7 (mod 8)` (checked for `n ≤ 325`). Symmetry gives only
powers of 2. The only `σ₁₁` available is the `E₁₂` inside `Θ_Λ`, and it is already used. For `n ≡ 7` the first set that is
not empty mod 2 is `{k² + l² + 2a² = n : 0 < k < l, a odd}`, whose parity is a class-number quantity, not a divisor sum.
-/

set_option autoImplicit false

namespace RH.ShellTwoAdic

open RH.RamanujanBlock (tauZ)
open RH.TwoSheets (golayShell)
open scoped ArithmeticFunction.sigma

/-! ## 1. The Leech shells over `ℤ` -/

/-- **Ramanujan's `691` on the Leech lattice, over `ℤ`**: `691 · golayShell n = 65520 (σ₁₁(n) − τ(n))`. -/
theorem golayShell_int {n : ℕ} (hn : n ≠ 0) : (691 : ℤ) * golayShell n = 65520 * ((σ 11 n : ℤ) - tauZ n) := by
  have h := RH.GolayTheta.golayShell_sigma hn
  have ht : RH.LeechLock.tau n = (tauZ n : ℂ) := RH.RamanujanBlock.tau_eq_tauZ n
  rw [ht] at h
  have h' : (((691 : ℤ) * golayShell n : ℤ) : ℂ) = ((65520 * ((σ 11 n : ℤ) - tauZ n) : ℤ) : ℂ) := by
    push_cast
    rw [h]
    ring
  exact_mod_cast h'

/-- The shells at `n = 3, 5, 7, 9`. -/
theorem golayShell_values : golayShell 3 = 16773120 ∧ golayShell 5 = 4629381120 ∧ golayShell 7 = 187489935360 ∧
    golayShell 9 = 2975551488000 := by
  have hv := RH.ShtukaThree.leechc_values
  have e : ∀ k, k < 12 → (golayShell k : ℤ) = (RH.ShtukaThree.leechVals[k]?).getD 0 := by
    intro k hk
    rw [RH.GolayTheta.golayShell_leechc hk, ← hv]
    simp [RH.LadderRing.lst, hk]
  have e3 := e 3 (by norm_num)
  have e5 := e 5 (by norm_num)
  have e7 := e 7 (by norm_num)
  have e9 := e 9 (by norm_num)
  simp only [RH.ShtukaThree.leechVals] at e3 e5 e7 e9
  norm_num at e3 e5 e7 e9
  exact ⟨by exact_mod_cast e3, by exact_mod_cast e5, by exact_mod_cast e7, by exact_mod_cast e9⟩

/-! ## 2. The octads carry the shell mod `2¹⁵` -/

/-- **The shell is the octads mod `2¹⁵`** at odd `n`. -/
theorem golayShell_octad {n : ℕ} (hn : n % 2 = 1) : (32768 : ℤ) ∣ golayShell n - 759 * 128 * octad n := by
  rw [golayShell_sheets hn]
  obtain ⟨r, hr⟩ := eight_dvd_repSet n
  rw [hr]
  exact ⟨rest n + r, by ring⟩

/-- **`τ` from the octads**: `τ(n) ≡ σ₁₁(n) − 600 C(n) (mod 2¹¹)` at every odd `n`. -/
theorem tau_octad_mod2048 {n : ℕ} (hn : n % 2 = 1) : (2048 : ℤ) ∣ tauZ n - σ 11 n + 600 * octad n := by
  have h1 := golayShell_int (n := n) (by omega)
  have h2 := golayShell_octad hn
  omega

/-! ## 3. Kolberg's tower -/

/-- `2¹² ∣ golayShell n` at odd `n`, and `2¹³, 2¹⁴, 2¹⁵` on `n ≡ 1, 5, 7 (8)`, `n ≡ 1 (4)`, `n ≡ 1 (8)`. -/
theorem golayShell_dvd {n : ℕ} (hn : n % 2 = 1) :
    (4096 : ℤ) ∣ golayShell n ∧ ((n % 8 = 1 ∨ n % 8 = 5 ∨ n % 8 = 7) → (8192 : ℤ) ∣ golayShell n) ∧
      (n % 4 = 1 → (16384 : ℤ) ∣ golayShell n) ∧ (n % 8 = 1 → (32768 : ℤ) ∣ golayShell n) := by
  have h := golayShell_octad hn
  refine ⟨?_, fun h8 => ?_, fun h4 => ?_, fun h8 => ?_⟩
  · have := octad_dvd_32 hn; omega
  · have := octad_dvd_64 h8; omega
  · have := octad_dvd_128 h4; omega
  · have := octad_dvd_256 h8; omega

/-- **`τ(n) ≡ σ₁₁(n) (mod 2⁸)` at every odd `n`.** -/
theorem tau_sigma_mod256 {n : ℕ} (hn : n % 2 = 1) : (256 : ℤ) ∣ tauZ n - σ 11 n := by
  have h := tau_octad_mod2048 hn
  have hc := octad_dvd_32 hn
  omega

/-- **`τ(n) ≡ σ₁₁(n) (mod 2⁹)` for `n ≡ 1, 5, 7 (mod 8)`.** -/
theorem tau_sigma_mod512 {n : ℕ} (hn : n % 8 = 1 ∨ n % 8 = 5 ∨ n % 8 = 7) : (512 : ℤ) ∣ tauZ n - σ 11 n := by
  have h := tau_octad_mod2048 (n := n) (by omega)
  have hc := octad_dvd_64 hn
  omega

/-- **`τ(n) ≡ σ₁₁(n) (mod 2¹⁰)` for `n ≡ 1 (mod 4)`.** -/
theorem tau_sigma_mod1024 {n : ℕ} (hn : n % 4 = 1) : (1024 : ℤ) ∣ tauZ n - σ 11 n := by
  have h := tau_octad_mod2048 (n := n) (by omega)
  have hc := octad_dvd_128 hn
  omega

/-- **`τ(n) ≡ σ₁₁(n) (mod 2¹¹)` for `n ≡ 1 (mod 8)`** (Kolberg's first class). -/
theorem tau_sigma_mod2048 {n : ℕ} (hn : n % 8 = 1) : (2048 : ℤ) ∣ tauZ n - σ 11 n := by
  have h := tau_octad_mod2048 (n := n) (by omega)
  have hc := octad_dvd_256 hn
  omega

/-- **Each bound is attained** on the shells: `2¹², 2¹³, 2¹⁴, 2¹⁵` exactly at `n = 3, 7, 5, 9`. -/
theorem golayShell_sharp :
    ¬ (8192 : ℤ) ∣ golayShell 3 ∧ ¬ (16384 : ℤ) ∣ golayShell 7 ∧ ¬ (32768 : ℤ) ∣ golayShell 5 ∧
      ¬ (65536 : ℤ) ∣ golayShell 9 := by
  obtain ⟨h3, h5, h7, h9⟩ := golayShell_values
  rw [h3, h5, h7, h9]
  norm_num

/-- **And on `τ`**: `τ ≢ σ₁₁ (mod 2⁹)` at `n = 3`, `(mod 2¹⁰)` at `7`, `(mod 2¹¹)` at `5`, `(mod 2¹²)` at `9`. -/
theorem tau_sigma_sharp :
    ¬ (512 : ℤ) ∣ tauZ 3 - σ 11 3 ∧ ¬ (1024 : ℤ) ∣ tauZ 7 - σ 11 7 ∧ ¬ (2048 : ℤ) ∣ tauZ 5 - σ 11 5 ∧
      ¬ (4096 : ℤ) ∣ tauZ 9 - σ 11 9 := by
  obtain ⟨h3, h5, h7, h9⟩ := golayShell_values
  have e3 := golayShell_int (n := 3) (by norm_num)
  have e5 := golayShell_int (n := 5) (by norm_num)
  have e7 := golayShell_int (n := 7) (by norm_num)
  have e9 := golayShell_int (n := 9) (by norm_num)
  rw [h3] at e3
  rw [h5] at e5
  rw [h7] at e7
  rw [h9] at e9
  push_cast at e3 e5 e7 e9
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ## 4. The two routes -/

/-- The lattice gives the certificate's statement `2⁷ ∣ n⁷ (τ(n) − σ₁₁(n))` at odd `n`. -/
theorem tauZ_mod128_of_shells {n : ℕ} (hn : n % 2 = 1) : (128 : ℤ) ∣ (n : ℤ) ^ 7 * (tauZ n - σ 11 n) :=
  Dvd.dvd.mul_left ((show (128 : ℤ) ∣ 256 by norm_num).trans (tau_sigma_mod256 hn)) _

/-- **Two routes to `2⁷`**: Ramanujan's equations (`RH.LehmerClasses.tauZ_mod128`) and the Leech shells
(`tauZ_mod128_of_shells`) prove the same congruence at odd `n`; the shells give one bit more. -/
theorem mod128_two_routes {n : ℕ} (hn : n % 2 = 1) :
    (128 : ℤ) ∣ (n : ℤ) ^ 7 * (tauZ n - σ 11 n) ∧ (128 : ℤ) ∣ (n : ℤ) ^ 7 * (tauZ n - σ 11 n) ∧
      (256 : ℤ) ∣ tauZ n - σ 11 n :=
  ⟨RH.LehmerClasses.tauZ_mod128 n, tauZ_mod128_of_shells hn, tau_sigma_mod256 hn⟩

theorem isCoprime_2048_pow {n : ℕ} (hn : n % 2 = 1) : IsCoprime (2048 : ℤ) ((n : ℤ) ^ 4) := by
  have h2 : IsCoprime (2 : ℤ) (n : ℤ) := Int.isCoprime_two_left.2 (by rw [Int.odd_iff]; omega)
  have h := (h2.pow_left (m := 11)).pow_right (n := 4)
  norm_num at h
  exact h

/-- **The octad count mod `2⁸` is a divisor sum** (the join of the two routes): at every odd `n`,
`600 C(n) ≡ 505 σ₁₁ + 266 n σ₉ + 199 n² σ₇ + 636 n³ σ₅ + 967 n⁴ σ₃ − 525 n⁵ σ₁ (mod 2¹¹)`. -/
theorem octad_divisor_sum {n : ℕ} (hn : n % 2 = 1) :
    (2048 : ℤ) ∣ 600 * octad n - (505 * σ 11 n + 266 * n * σ 9 n + 199 * (n : ℤ) ^ 2 * σ 7 n +
      636 * (n : ℤ) ^ 3 * σ 5 n + 967 * (n : ℤ) ^ 4 * σ 3 n - 525 * (n : ℤ) ^ 5 * σ 1 n) := by
  have hc := (isCoprime_2048_pow hn).dvd_of_dvd_mul_left (RH.LehmerClasses.tauZ_mod2048 n)
  have hl := tau_octad_mod2048 hn
  have h := dvd_sub hc hl
  rw [← dvd_neg]
  have e : -(600 * octad n - (505 * (σ 11 n : ℤ) + 266 * n * σ 9 n + 199 * (n : ℤ) ^ 2 * σ 7 n +
      636 * (n : ℤ) ^ 3 * σ 5 n + 967 * (n : ℤ) ^ 4 * σ 3 n - 525 * (n : ℤ) ^ 5 * σ 1 n)) =
      tauZ n + 504 * σ 11 n + 266 * n * σ 9 n + 199 * (n : ℤ) ^ 2 * σ 7 n + 636 * (n : ℤ) ^ 3 * σ 5 n +
        967 * (n : ℤ) ^ 4 * σ 3 n - 525 * (n : ℤ) ^ 5 * σ 1 n - (tauZ n - σ 11 n + 600 * octad n) := by ring
  rw [e]
  exact h

/-- **Kolberg's first class as a divisor-sum congruence**: on `n ≡ 1 (mod 8)` the octads vanish mod `2⁸`, so
`F(n) ≡ σ₁₁(n) (mod 2¹¹)` there, i.e. `2¹¹ ∣ 505 σ₁₁ + 266 n σ₉ + 199 n² σ₇ + 636 n³ σ₅ + 967 n⁴ σ₃ − 525 n⁵ σ₁`. -/
theorem divisor_sum_mod2048_one {n : ℕ} (hn : n % 8 = 1) :
    (2048 : ℤ) ∣ 505 * σ 11 n + 266 * n * σ 9 n + 199 * (n : ℤ) ^ 2 * σ 7 n + 636 * (n : ℤ) ^ 3 * σ 5 n +
      967 * (n : ℤ) ^ 4 * σ 3 n - 525 * (n : ℤ) ^ 5 * σ 1 n := by
  have h := octad_divisor_sum (n := n) (by omega)
  obtain ⟨c, hc⟩ := octad_dvd_256 hn
  have h600 : (2048 : ℤ) ∣ 600 * octad n := ⟨75 * c, by rw [hc]; ring⟩
  have e : 505 * (σ 11 n : ℤ) + 266 * n * σ 9 n + 199 * (n : ℤ) ^ 2 * σ 7 n + 636 * (n : ℤ) ^ 3 * σ 5 n +
      967 * (n : ℤ) ^ 4 * σ 3 n - 525 * (n : ℤ) ^ 5 * σ 1 n = 600 * octad n - (600 * octad n - (505 * σ 11 n +
        266 * n * σ 9 n + 199 * (n : ℤ) ^ 2 * σ 7 n + 636 * (n : ℤ) ^ 3 * σ 5 n + 967 * (n : ℤ) ^ 4 * σ 3 n -
        525 * (n : ℤ) ^ 5 * σ 1 n)) := by ring
  rw [e]
  exact dvd_sub h600 h

/-! ## 5. Kolberg's class `7 (mod 8)` -/

/-- **`Kolberg705` on the Leech shells**: `τ ≡ 705 σ₁₁ (mod 2¹⁴)` on `n ≡ 7 (mod 8)` iff
`2¹⁸ ∣ 691 · golayShell n + 65520 · 704 · σ₁₁(n)` there. -/
theorem kolberg705_iff_shells : RH.LehmerClasses.Kolberg705 ↔
    ∀ n : ℕ, n % 8 = 7 → (262144 : ℤ) ∣ 691 * golayShell n + 65520 * 704 * σ 11 n := by
  constructor
  · intro hK n hn
    have h1 := golayShell_int (n := n) (by omega)
    obtain ⟨k, hk⟩ := hK n hn
    exact ⟨-4095 * k, by linear_combination h1 - 65520 * hk⟩
  · intro h n hn
    have h1 := golayShell_int (n := n) (by omega)
    obtain ⟨m, hm⟩ := h n hn
    have h3 : (16 : ℤ) * (4095 * (705 * σ 11 n - tauZ n)) = 16 * (16384 * m) := by linear_combination hm - h1
    have h2 : (16384 : ℤ) ∣ 4095 * (705 * σ 11 n - tauZ n) := ⟨m, mul_left_cancel₀ (by norm_num) h3⟩
    have hcop : IsCoprime (16384 : ℤ) 4095 := by norm_num [Int.isCoprime_iff_gcd_eq_one]
    obtain ⟨j, hj⟩ := hcop.dvd_of_dvd_mul_left h2
    exact ⟨-j, by linear_combination -hj⟩

/-- The shell form of Kolberg's class `7 (mod 8)`, from `RH.LehmerClasses.kolberg705`. -/
theorem golayShell_kolberg705 {n : ℕ} (hn : n % 8 = 7) :
    (262144 : ℤ) ∣ 691 * golayShell n + 65520 * 704 * σ 11 n :=
  kolberg705_iff_shells.1 RH.LehmerClasses.kolberg705 n hn

/-- **Kolberg's residue read back into the octads**: on `n ≡ 7 (mod 8)`, `75 C(n) ≡ −88 σ₁₁(n) (mod 2⁸)`. -/
theorem kolberg705_octad {n : ℕ} (hn : n % 8 = 7) : (256 : ℤ) ∣ 75 * octad n + 88 * σ 11 n := by
  have hK := RH.LehmerClasses.kolberg705 n hn
  have hl := tau_octad_mod2048 (n := n) (by omega)
  omega

end RH.ShellTwoAdic

#print axioms RH.ShellTwoAdic.golayShell_int
#print axioms RH.ShellTwoAdic.golayShell_values
#print axioms RH.ShellTwoAdic.golayShell_octad
#print axioms RH.ShellTwoAdic.tau_octad_mod2048
#print axioms RH.ShellTwoAdic.golayShell_dvd
#print axioms RH.ShellTwoAdic.tau_sigma_mod256
#print axioms RH.ShellTwoAdic.tau_sigma_mod512
#print axioms RH.ShellTwoAdic.tau_sigma_mod1024
#print axioms RH.ShellTwoAdic.tau_sigma_mod2048
#print axioms RH.ShellTwoAdic.golayShell_sharp
#print axioms RH.ShellTwoAdic.tau_sigma_sharp
#print axioms RH.ShellTwoAdic.tauZ_mod128_of_shells
#print axioms RH.ShellTwoAdic.mod128_two_routes
#print axioms RH.ShellTwoAdic.octad_divisor_sum
#print axioms RH.ShellTwoAdic.divisor_sum_mod2048_one
#print axioms RH.ShellTwoAdic.kolberg705_iff_shells
#print axioms RH.ShellTwoAdic.golayShell_kolberg705
#print axioms RH.ShellTwoAdic.kolberg705_octad
