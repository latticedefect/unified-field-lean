import Vendor.Whole.Dec30.GoldenLadder.PrimeData

/-!
# The icosians of every norm, and every rung of the golden ladder

With the Hecke recursion (`Hecke.lean`) at every prime of `ℤ[φ]` (`PrimeData.lean`), the number of icosians of reduced norm `n`,
for every natural `n`, is `120 ∏_{p^e ∥ n} f(p, e)` (`count_nat`), with the local factors (`locFac`)

* `(1 + p + ⋯ + p^e)²` at a split prime `p ≡ ±1 (mod 5)`: the two primes above `p`;
* `1 + p² + ⋯ + p^{2e}` at an inert prime `p ≡ ±2 (mod 5)`, 2 included: one prime of norm `p²`;
* `1 + 5 + ⋯ + 5^{2e}` at 5 = `(2 + φ)²` up to a unit: the ramified prime of norm 5, to the power `2e`.

At `(2 + φ) n` the factor at 5 is `1 + 5 + ⋯ + 5^{2e+1}` (`count_ram_nat`). That is `120` times the sum of the norms of the ideals
of `ℤ[φ]` dividing the norm: the icosians' theta series has no cusp part.

On the golden ladder (`rung_count_odd`, `rung_count_even`) this gives **every rung**: on an odd rung the window holds
`120 · N(L_m)` points (`odd_rung_all`, rung 55 included), on an even rung `120 · N_√5(F_m)` (`even_rung_all`), where `N`, `N_√5` are
the products of local factors. `rung_two` … `rung_twelve` evaluate the even rungs up to 12: `120 · 6`, `120 · 60`, `120 · 510`,
`120 · 3000`, `120 · 22464`, `120 · 186186`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell

local notation "φ" => Real.goldenRatio

attribute [-instance] Classical.decEq Classical.propDecidable

/-! ### Powers in `ℤ[φ]` -/

theorem cm_mul_mul (a b c d : Z2) : cm (cm a b) (cm c d) = cm (cm a c) (cm b d) :=
  Prod.ext (by simp only [cm]; ring) (by simp only [cm]; ring)

theorem zp_mul (a b : Z2) : ∀ e, cm (zp a e) (zp b e) = zp (cm a b) e
  | 0 => by simp only [zp, cm_one_left]
  | e + 1 => by simp only [zp]; rw [cm_mul_mul, zp_mul a b e]

theorem zp_add (a : Z2) (f : ℕ) : ∀ e, zp a (e + f) = cm (zp a e) (zp a f)
  | 0 => by simp only [zp, zero_add, cm_one_left]
  | e + 1 => by rw [Nat.succ_add]; simp only [zp]; rw [zp_add a f e, cm_assoc]

theorem zp_nat (p : ℕ) : ∀ e, zp ((p : ℤ), 0) e = (((p ^ e : ℕ) : ℤ), 0)
  | 0 => by simp [zp]
  | e + 1 => by
    simp only [zp]; rw [zp_nat p e]
    exact Prod.ext (by simp [cm, pow_succ]; ring) (by simp [cm])

theorem rdp_zp {p : ℕ} {r : ZMod p} (hr : r ^ 2 = r + 1) (a : Z2) : ∀ e, rdp r (zp a e) = rdp r a ^ e
  | 0 => by simp [zp, rdp]
  | e + 1 => by simp only [zp]; rw [rdp_cm hr, rdp_zp hr a e, pow_succ, mul_comm]

theorem nat_pair_mul (a b : ℕ) : (((a * b : ℕ) : ℤ), (0 : ℤ)) = cm (((a : ℕ) : ℤ), 0) (((b : ℕ) : ℤ), 0) :=
  Prod.ext (by simp [cm]) (by simp [cm])

theorem not_dvdZ_of_rdp {p : ℕ} {r : ZMod p} (hr : r ^ 2 = r + 1) {π μ : Z2} (hπ : rdp r π = 0) (hμ : rdp r μ ≠ 0) :
    ¬ DvdZ π μ := by
  rintro ⟨w, rfl⟩
  rw [rdp_cm hr, hπ, zero_mul] at hμ
  exact hμ rfl

theorem not_dvdZ_nat (l m : ℕ) (h : ¬ l ∣ m) : ¬ DvdZ ((l : ℤ), 0) ((m : ℤ), 0) := by
  rintro ⟨w, hw⟩
  have h1 := congrArg Prod.fst hw
  simp only [cm, zero_mul, add_zero] at h1
  exact h (Int.natCast_dvd_natCast.1 ⟨w.1, h1⟩)

theorem natCast_ne_zero_of_not_dvd {p m : ℕ} (h : ¬ p ∣ m) : (m : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]; exact h

/-! ### The local factors -/

/-- The local factor at `p^e`. -/
def locFac (p e : ℕ) : ℕ :=
  if p = 5 then sigq 5 (2 * e) else if p % 5 = 1 ∨ p % 5 = 4 then sigq p e ^ 2 else sigq (p ^ 2) e

theorem card_zp_scale (z : Z2) : ∀ v, (Tn (cm (zp (2, -1) v) z)).card = (Tn z).card
  | 0 => by simp only [zp, cm_one_left]
  | v + 1 => by simp only [zp]; rw [cm_assoc, card_unit_scale, card_zp_scale z v]

theorem five_split (v m : ℕ) :
    (((5 ^ v * m : ℕ) : ℤ), (0 : ℤ)) = cm (zp (2, 1) (2 * v)) (cm (zp (2, -1) v) ((m : ℤ), 0)) := by
  rw [two_mul, zp_add, zp_mul, ← cm_assoc, zp_mul, show cm (cm (2, 1) (2, 1)) (2, -1) = (((5 : ℕ) : ℤ), (0 : ℤ)) by decide,
    zp_nat, nat_pair_mul]

theorem five_not_dvd (v m : ℕ) (h5 : ¬ 5 ∣ m) : ¬ DvdZ (2, 1) (cm (zp (2, -1) v) ((m : ℤ), 0)) := by
  apply not_dvdZ_of_rdp (r := (3 : ZMod 5)) (by decide) (by decide)
  rw [rdp_cm (by decide), rdp_zp (by decide), show rdp (3 : ZMod 5) (2, -1) = -1 by decide]
  have hm : rdp (3 : ZMod 5) ((m : ℤ), 0) ≠ 0 := by
    simp only [rdp, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
    exact natCast_ne_zero_of_not_dvd h5
  exact mul_ne_zero (pow_ne_zero _ (by decide)) hm

/-- **The ramified prime to an odd power**: `#T((2 + φ) 5^v m) = σ₅(2v + 1) #T(m)` for `5 ∤ m`. -/
theorem count_ram_pow (v m : ℕ) (h5 : ¬ 5 ∣ m) :
    (Tn (cm (2, 1) (((5 ^ v * m : ℕ) : ℤ), 0))).card = sigq 5 (2 * v + 1) * (Tn ((m : ℤ), 0)).card := by
  have e : cm (2, 1) (((5 ^ v * m : ℕ) : ℤ), 0) = cm (zp (2, 1) (2 * v + 1)) (cm (zp (2, -1) v) ((m : ℤ), 0)) := by
    rw [five_split]; simp only [zp]; rw [cm_assoc]
  rw [e, hecke pd_ram _ (five_not_dvd v m h5), card_zp_scale]

/-- **The ramified prime to an even power**: `#T(5^v m) = σ₅(2v) #T(m)` for `5 ∤ m`. -/
theorem count_five_pow (v m : ℕ) (h5 : ¬ 5 ∣ m) :
    (Tn (((5 ^ v * m : ℕ) : ℤ), 0)).card = sigq 5 (2 * v) * (Tn ((m : ℤ), 0)).card := by
  rw [five_split, hecke pd_ram _ (five_not_dvd v m h5), card_zp_scale]

/-- **The local factor at one prime**: `#T(p^e m) = f(p, e) #T(m)` for `p ∤ m`. -/
theorem count_local (p e m : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) :
    (Tn (((p ^ e * m : ℕ) : ℤ), 0)).card = locFac p e * (Tn ((m : ℤ), 0)).card := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h5 : p = 5
  · subst h5
    rw [count_five_pow e m hpm, locFac, if_pos rfl]
  by_cases hs : p % 5 = 1 ∨ p % 5 = 4
  · have hp2 : p ≠ 2 := by rintro rfl; omega
    obtain ⟨P⟩ := exists_gprime p hs
    set Q := P.bar with hQ
    have hpq : cm P.q Q.q = ((p : ℤ), 0) := by rw [hQ]; show cm P.q (conjZ P.q) = _; rw [cm_conjZ, P.hq]
    have hapart : rdp P.r Q.q ≠ 0 := by
      rw [hQ]; show rdp P.r (conjZ P.q) ≠ 0
      have := rdp_conjZ (1 - P.r) P.q
      rw [sub_sub_cancel] at this
      rw [this]; exact P.other h5
    have e1 : (((p ^ e * m : ℕ) : ℤ), (0 : ℤ)) = cm (zp P.q e) (cm (zp Q.q e) ((m : ℤ), 0)) := by
      rw [← cm_assoc, zp_mul, hpq, zp_nat, nat_pair_mul]
    have hm : (m : ZMod p) ≠ 0 := natCast_ne_zero_of_not_dvd hpm
    have hμ1 : ¬ DvdZ P.q (cm (zp Q.q e) ((m : ℤ), 0)) := by
      apply not_dvdZ_of_rdp P.hr P.hq0
      rw [rdp_cm P.hr, rdp_zp P.hr]
      simp only [rdp, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
      exact mul_ne_zero (pow_ne_zero _ hapart) hm
    have hμ2 : ¬ DvdZ Q.q ((m : ℤ), 0) := by
      apply not_dvdZ_of_rdp Q.hr Q.hq0
      simp only [rdp, Int.cast_natCast, Int.cast_zero, zero_mul, add_zero]
      exact hm
    rw [e1, hecke (pd_split P hp2 h5) _ hμ1, hecke (pd_split Q hp2 h5) _ hμ2, locFac, if_neg h5, if_pos hs]
    ring
  · have e1 : (((p ^ e * m : ℕ) : ℤ), (0 : ℤ)) = cm (zp ((p : ℤ), 0) e) ((m : ℤ), 0) := by
      rw [zp_nat, nat_pair_mul]
    rw [e1, locFac, if_neg h5, if_neg hs]
    by_cases h2 : p = 2
    · subst h2
      have hd := hecke pd_two ((m : ℤ), 0) (not_dvdZ_nat 2 m hpm) e
      simpa using hd
    · have h5' : p % 5 = 2 ∨ p % 5 = 3 := by
        have hne : p % 5 ≠ 0 := by
          intro h0
          exact h5 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 (Nat.dvd_of_mod_eq_zero h0)).symm
        omega
      exact hecke (pd_inert' p h2 h5') _ (not_dvdZ_nat p m hpm) e

/-! ### Every norm -/

/-- The product of the local factors of `n`. -/
def normCount (n : ℕ) : ℕ := n.factorization.prod locFac

/-- **`120 ∏ f(p, e)` icosians of reduced norm `n`, for every natural `n ≠ 0`.** -/
theorem count_nat (n : ℕ) (hn : n ≠ 0) : (Tn ((n : ℤ), 0)).card = 120 * normCount n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n = 1
    · subst h1
      simp only [normCount, Nat.factorization_one, Finsupp.prod_zero_index, Nat.cast_one, mul_one]
      exact card_Tn_one
    have hp : n.minFac.Prime := Nat.minFac_prime h1
    set p := n.minFac with hpdef
    set e := n.factorization p with he
    set m := n / p ^ e with hmdef
    have hn_eq : p ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hpm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn
    have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hn_eq; exact hn hn_eq.symm
    have he1 : 1 ≤ e := hp.factorization_pos_of_dvd hn (Nat.minFac_dvd n)
    have hmlt : m < n := by
      rw [hmdef]
      exact Nat.div_lt_self (Nat.pos_of_ne_zero hn) (Nat.one_lt_pow (by omega) hp.one_lt)
    have hT := count_local p e m hp hpm
    rw [hn_eq] at hT
    rw [hT, ih m hmlt hm0]
    have hprod : normCount n = locFac p e * normCount m := by
      unfold normCount
      rw [hmdef, Nat.factorization_ordCompl n p, he]
      exact (Finsupp.mul_prod_erase n.factorization p locFac
        (Finsupp.mem_support_iff.2 (by omega))).symm
    rw [hprod]; ring

/-- **The same on real quaternions**: `120 ∏ f(p, e)` icosians of squared length `n`. -/
theorem count_nat_ncard (n : ℕ) (hn : n ≠ 0) :
    {x : Quaternion ℝ | x ∈ icosianRing ∧ Quaternion.normSq x = n}.ncard = 120 * normCount n := by
  rw [ncard_icosian, count_nat n hn]

/-- The product of the local factors of `(2 + φ) n`: the factor at 5 to the odd power. -/
def normCountR (n : ℕ) : ℕ := sigq 5 (2 * n.factorization 5 + 1) * normCount (n / 5 ^ n.factorization 5)

/-- **`120 ∏ f` icosians of reduced norm `(2 + φ) n`, for every natural `n ≠ 0`.** -/
theorem count_ram_nat (n : ℕ) (hn : n ≠ 0) : (Tn (cm (2, 1) ((n : ℤ), 0))).card = 120 * normCountR n := by
  have hp5 : Nat.Prime 5 := by norm_num
  have hn_eq : 5 ^ n.factorization 5 * (n / 5 ^ n.factorization 5) = n := Nat.ordProj_mul_ordCompl_eq_self n 5
  have h5 : ¬ 5 ∣ n / 5 ^ n.factorization 5 := Nat.not_dvd_ordCompl hp5 hn
  have hm0 : n / 5 ^ n.factorization 5 ≠ 0 := by intro h0; rw [h0, mul_zero] at hn_eq; exact hn hn_eq.symm
  have hT := count_ram_pow (n.factorization 5) (n / 5 ^ n.factorization 5) h5
  rw [hn_eq] at hT
  rw [hT, count_nat _ hm0, normCountR]; ring

/-! ### Every rung -/

theorem lucas_pos : ∀ n : ℕ, 0 < lucas n
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by rw [lucas_add_two]; have := lucas_pos (n + 1); have := lucas_pos n; omega

/-- **Every odd rung**: the window holds `120 ∏ f(p, e)` points over the factorization of `L_m`. -/
theorem odd_rung_all {m : ℕ} (hm : Odd m) :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * m) ∧ across v < Real.goldenRatio⁻¹}.ncard =
      120 * normCount (lucas m).toNat := by
  rw [rung_count_odd hm]
  have hl := lucas_pos m
  have e : ((lucas m : ℤ) : ℝ) = (((lucas m).toNat : ℕ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hl.le]
  rw [e, count_nat_ncard _ (by omega)]

theorem even_rung_Tn {m : ℕ} (hm : Even m) :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * m) ∧ across v < Real.goldenRatio⁻¹}.ncard =
      (Tn (cm (2, 1) ((Nat.fib m : ℤ), 0))).card := by
  rw [rung_count_even hm, ← RH.IcosianPrimes.ncard_eq_Tn, gold_cm]
  congr 3
  ext x
  simp [gold]

/-- **Every even rung**: the window holds `120 ∏ f` points over the factorization of `(2 + φ) F_m`. -/
theorem even_rung_all {m : ℕ} (hm : Even m) (hm0 : m ≠ 0) :
    {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * m) ∧ across v < Real.goldenRatio⁻¹}.ncard =
      120 * normCountR (Nat.fib m) := by
  rw [even_rung_Tn hm, count_ram_nat _ (Nat.fib_pos.2 (Nat.pos_of_ne_zero hm0)).ne']

/-! ### The even rungs up to 12 -/

theorem T_one : (Tn (((1 : ℕ) : ℤ), 0)).card = 120 := by simp only [Nat.cast_one]; exact card_Tn_one

theorem count_local' (p e m n : ℕ) (hp : p.Prime) (hpm : ¬ p ∣ m) (hn : p ^ e * m = n) :
    (Tn ((n : ℤ), 0)).card = locFac p e * (Tn ((m : ℤ), 0)).card := by
  rw [← hn]; exact count_local p e m hp hpm

theorem ram_coprime (n : ℕ) (h5 : ¬ 5 ∣ n) : (Tn (cm (2, 1) ((n : ℤ), 0))).card = 6 * (Tn ((n : ℤ), 0)).card := by
  have := count_ram_pow 0 n h5
  simp only [pow_zero, one_mul] at this
  rw [this]; rfl

/-- Rung 2: `F₂ = 1`, `120 · 6`. -/
theorem rung_two : {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 2) ∧ across v < Real.goldenRatio⁻¹}.ncard = 120 * 6 := by
  rw [even_rung_Tn (by decide), show Nat.fib 2 = 1 by decide, ram_coprime 1 (by norm_num), T_one]

/-- Rung 4: `F₄ = 3`, inert, `120 · 6 · 10`. -/
theorem rung_four : {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 4) ∧ across v < Real.goldenRatio⁻¹}.ncard =
    120 * (6 * 10) := by
  rw [even_rung_Tn (by decide), show Nat.fib 4 = 3 by decide, ram_coprime 3 (by norm_num),
    count_local' 3 1 1 3 (by norm_num) (by norm_num) (by norm_num), T_one]
  decide

/-- **Rung 6**: `F₆ = 8 = 2³`, `120 · 6 · 85 = 61,200`. -/
theorem rung_six : {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 6) ∧ across v < Real.goldenRatio⁻¹}.ncard =
    120 * (6 * 85) := by
  rw [even_rung_Tn (by decide), show Nat.fib 6 = 8 by decide, ram_coprime 8 (by norm_num),
    count_local' 2 3 1 8 (by norm_num) (by norm_num) (by norm_num), T_one]
  decide

/-- Rung 8: `F₈ = 21 = 3 · 7`, both inert, `120 · 6 · 10 · 50`. -/
theorem rung_eight : {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 8) ∧ across v < Real.goldenRatio⁻¹}.ncard =
    120 * (6 * 10 * 50) := by
  rw [even_rung_Tn (by decide), show Nat.fib 8 = 21 by decide, ram_coprime 21 (by norm_num),
    count_local' 3 1 7 21 (by norm_num) (by norm_num) (by norm_num),
    count_local' 7 1 1 7 (by norm_num) (by norm_num) (by norm_num), T_one]
  decide

/-- **Rung 10**: `F₁₀ = 55 = 5 · 11`, the ramified prime cubed, `120 · 156 · 144`. -/
theorem rung_ten : {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 10) ∧ across v < Real.goldenRatio⁻¹}.ncard =
    120 * (156 * 144) := by
  rw [even_rung_Tn (by decide), show Nat.fib 10 = 5 ^ 1 * 11 by decide, count_ram_pow 1 11 (by norm_num),
    count_local' 11 1 1 11 (by norm_num) (by norm_num) (by norm_num), T_one]
  decide

/-- Rung 12: `F₁₂ = 144 = 2⁴ · 3²`, `120 · 6 · 341 · 91`. -/
theorem rung_twelve : {v : Fin 8 → ℤ | RH.DLadder.Qi v = 2 * Nat.fib (2 * 12) ∧ across v < Real.goldenRatio⁻¹}.ncard =
    120 * (6 * 341 * 91) := by
  rw [even_rung_Tn (by decide), show Nat.fib 12 = 144 by decide, ram_coprime 144 (by norm_num),
    count_local' 2 4 9 144 (by norm_num) (by norm_num) (by norm_num),
    count_local' 3 2 1 9 (by norm_num) (by norm_num) (by norm_num), T_one]
  decide

end RH.GoldenLadder

end
