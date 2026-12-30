import Vendor.Whole.Dec30.GoldenLadder.Hecke
import Vendor.Whole.Dec30.IcosianPrimes.EveryPrime

/-!
# The data of the Hecke recursion at every prime of `ℤ[φ]`

**What the tree had**, used here by name: above a split prime, `card_T`, `cover`, `assoc_or_coprime` (`PrimeCount.lean`); at an
inert odd prime, `RH.IcosianPrimes.card_T_inert`, `cover_inert`, `assoc_or_coprime_inert`, `exists_IPrime` (`InertCount.lean`,
joins record 446); at 2, `count_two`, `kill`, `factor_of_evI`, `two_form` (`InertTwo.lean`); at the ramified `2 + φ`, the count 720
(`RH.IcosianPrimes.count_ramified`, read from `RH.Connect.H4Fold.second_shell`) and, for its dichotomy, `assoc_or_coprime`, which
holds for any prime element whose norm is a rational prime.

* `pd_split`, `pd_inert'`, `pd_two`: the data `PData` at a split prime, an inert odd prime, and 2.
* At the ramified prime: `P5`, the prime `2 + φ` above 5 with the double root `3` of `x² = x + 1` modulo 5; `zdiv5` (division by
  `2 + φ` when `a + 3b ≡ 0 (mod 5)`), `ram_rdp` (an element of norm 5 vanishes at 3), **`gcd_cases_ram`** (the right gcd of `x` and
  `2 + φ`, when `2 + φ` divides `nrd x`, is a step of norm `2 + φ` or `2 + φ` itself), `cover_ram`, **`pd_ram`**.
* `card_unit_scale`: multiplying by the unit `φ⁻¹` carries the icosians of norm `ν` onto those of norm `(2 − φ) ν`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.Connect.H4Fold RH.SeedShell

local notation "φ" => Real.goldenRatio
local notation "ψ" => Real.goldenConj

attribute [-instance] Classical.decEq Classical.propDecidable

/-! ### A split prime -/

theorem pd_split {p : ℕ} [Fact p.Prime] (P : GPrime p) (hp2 : p ≠ 2) (hp5 : p ≠ 5) : PData P.q p where
  hpos := P.hpos
  card := card_T P hp2 hp5
  cover x := by
    rintro ⟨w, hw⟩
    exact cover P hp2 hp5 x (by rw [hw, rdp_cm P.hr, P.hq0, zero_mul])
  uniq := uniq_of_assoc (fun _ _ hg hg' => assoc_or_coprime P hg hg')

/-! ### An inert odd prime -/

theorem pd_inert {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K ℓ]
    (P : RH.IcosianPrimes.IPrime ℓ K) : PData ((ℓ : ℤ), 0) (ℓ ^ 2) where
  hpos := by
    have := RH.IcosianPrimes.gold_qL (ℓ := ℓ)
    simp only [RH.IcosianPrimes.qL] at this
    rw [this]; exact_mod_cast (Fact.out : ℓ.Prime).pos
  card := RH.IcosianPrimes.card_T_inert P
  cover x := by
    rintro ⟨w, hw⟩
    exact RH.IcosianPrimes.cover_inert P x (by
      rw [hw, RH.IcosianPrimes.rdK_cm P.hr]
      have := RH.IcosianPrimes.rdK_qL P
      simp only [RH.IcosianPrimes.qL] at this
      rw [this, zero_mul])
  uniq := uniq_of_assoc (fun _ _ hg hg' => RH.IcosianPrimes.assoc_or_coprime_inert P hg hg')

theorem pd_inert' (l : ℕ) [Fact l.Prime] (h2 : l ≠ 2) (h5 : l % 5 = 2 ∨ l % 5 = 3) : PData ((l : ℤ), 0) (l ^ 2) := by
  obtain ⟨L, _, _, _, _, ⟨P⟩⟩ := RH.IcosianPrimes.exists_IPrime l h2 h5
  exact pd_inert P

/-! ### The inert 2 -/

theorem inPiR_two_iff (x : IR) : InPiR (2, 0) x ↔ EvI x := by
  constructor
  · rintro ⟨z, rfl⟩; exact ⟨z, (add_self_eq z).symm⟩
  · rintro ⟨y, rfl⟩; exact ⟨y, add_self_eq y⟩

theorem pd_two : PData (2, 0) 4 where
  hpos := by simp [gold]
  card := by rw [count_two]
  cover x := by
    rintro ⟨w, hw⟩
    by_cases hev : EvI x
    · obtain ⟨y, rfl⟩ := hev
      exact ⟨y * hstar (stepG 0), stepG 0, nrdZ_stepG 0, by
        rw [mul_assoc, hstar_mul_self, nrdZ_stepG, ← scl_comm, ← add_self_eq]⟩
    · obtain ⟨i, hi, -⟩ := kill x hev (by rw [hw]; simp only [cm]; omega) (by rw [hw]; simp only [cm]; omega)
      obtain ⟨y, hy⟩ := factor_of_evI hi
      exact ⟨y, stepG i, nrdZ_stepG i, hy⟩
  uniq x y y' b b' hb hb' hx hx' hn := by
    rw [inPiR_two_iff] at hn
    obtain ⟨c, i, hc, rfl⟩ := two_form hb
    obtain ⟨c', j, hc', rfl⟩ := two_form hb'
    have hn2 : nrdZ x = cm (nrdZ y) (2, 0) := by rw [hx, nrdZ_mul, nrdZ_mul, hc, nrdZ_stepG, cm_one_left]
    obtain ⟨k, -, hk⟩ := kill x hn (by rw [hn2]; simp only [cm]; omega) (by rw [hn2]; simp only [cm]; omega)
    have hik : i = k := hk i (by rw [hx, ← mul_assoc]; exact evI_of_factor (y * c) i)
    have hjk : j = k := hk j (by rw [hx', ← mul_assoc]; exact evI_of_factor (y' * c') j)
    have hij : j = i := hjk.trans hik.symm
    subst hij
    refine ⟨c' * hstar c, ?_, ?_⟩
    · rw [nrdZ_mul, nrdZ_hstar, hc, hc', cm_one_left]
    · rw [mul_assoc, ← mul_assoc (hstar c), hstar_mul_unit hc, one_mul]

/-! ### The ramified prime `2 + φ` -/

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- **The prime `2 + φ` above 5**, at the double root `3` of `x² = x + 1` modulo 5. -/
def P5 : GPrime 5 where
  r := 3
  q := (2, 1)
  hr := by decide
  hq := by decide
  hq0 := by decide
  hpos := by simp only [gold]; push_cast; linarith [Real.goldenRatio_pos]
  hpos' := by simp only [gold']; push_cast; linarith [Real.neg_one_lt_goldenConj]

theorem zdiv5 {z : Z2} (h : rdp (3 : ZMod 5) z = 0) : ∃ w, z = cm (2, 1) w := by
  have h' : ((z.1 + z.2 * 3 : ℤ) : ZMod 5) = 0 := by simpa [rdp] using h
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).1 h'
  refine ⟨(3 * k - 2 * z.2, z.2 - k), ?_⟩
  push_cast at hk
  ext <;> simp only [cm] <;> linarith

theorem ram_rdp {z : Z2} (hz : normN z = 5) : rdp (3 : ZMod 5) z = 0 := by
  have h := normN_mod (r := (3 : ZMod 5)) (by decide) z
  rw [hz, show (1 - 3 : ZMod 5) = 3 by decide] at h
  have h0 : ((5 : ℤ) : ZMod 5) = 0 := by decide
  rw [h0] at h
  exact mul_self_eq_zero.1 h.symm

/-- **The right gcd of `x` and `2 + φ`**, when `2 + φ` divides `nrd x`. -/
theorem gcd_cases_ram (x : IR) (hx : DvdZ (2, 1) (nrdZ x)) :
    (∃ y g : IR, nrdZ g = (2, 1) ∧ x = y * g) ∨ ∃ w : IR, x = w * scl (2, 1) := by
  obtain ⟨d, a, b, u, v, hd, hxu, hqv⟩ := bezout _ x (scl P5.q) rfl
  have hNq := NI_scl_q P5
  have hNd : NI d ∣ 5 ^ 2 := ⟨NI v, by rw [pow_two, ← hNq, hqv, NI_mul, mul_comm]⟩
  obtain ⟨i, hi, hdi⟩ := (Nat.dvd_prime_pow (Fact.out : Nat.Prime 5)).1 hNd
  interval_cases i
  · -- `N d = 1`: impossible
    exfalso
    have hn1 : normN (nrdZ d) = 1 := normN_of_NI (by simpa using hdi)
    obtain ⟨he, -⟩ := inv_of_normN_one hn1
    set e := scl (conjZ (nrdZ d)) * hstar d
    have h1 : (1 : IR) = (e * a) * x + (e * b) * scl P5.q := by rw [← he, hd]; noncomm_ring
    obtain ⟨m, hm⟩ := hx
    have hxx : x * hstar x = scl P5.q * scl m := by rw [self_mul_hstar, hm, scl_mul]; rfl
    have hsx : hstar x = scl P5.q * ((e * a) * scl m + (e * b) * hstar x) := by
      calc hstar x = ((e * a) * x + (e * b) * scl P5.q) * hstar x := by rw [← h1, one_mul]
        _ = (e * a) * (x * hstar x) + (e * b) * (scl P5.q * hstar x) := by noncomm_ring
        _ = _ := by rw [hxx, scl_central, scl_central, mul_add]
    set W := (e * a) * scl m + (e * b) * hstar x
    have hx2 : x = hstar W * scl P5.q := by
      rw [← hstar_hstar x, hsx, hstar_mul, hstar_scl]
    have h3 : (1 : IR) = ((e * a) * hstar W + e * b) * scl P5.q := by
      rw [h1]; nth_rewrite 1 [hx2]; noncomm_ring
    have h4 := congrArg NI h3
    rw [NI_one, NI_mul, hNq] at h4
    rcases Nat.eq_zero_or_pos (NI ((e * a) * hstar W + e * b)) with h5 | h5
    · rw [h5] at h4; omega
    · nlinarith
  · -- `N d = 5`: a step
    left
    have hdp : NI d = 5 := by simpa using hdi
    have hn : normN (nrdZ d) = 5 := normN_of_NI hdp
    have hd0 : d ≠ 0 := by
      intro h; rw [h, (NI_eq_zero 0).2 rfl] at hdp; omega
    obtain ⟨ε, hε⟩ := zdiv5 (ram_rdp hn)
    have hε1 : normN ε = 1 := by
      have h := congrArg normN hε
      rw [normN_cm, hn, show normN (2, 1) = 5 by decide] at h
      omega
    have hgd : 0 < gold (nrdZ d) := by
      rw [gold_nrdZ]; exact normSq_pos' (fun h => hd0 (Subtype.ext h))
    have hεpos : 0 < gold ε := by
      have h1 : gold (nrdZ d) = gold (2, 1) * gold ε := by rw [hε, gold_cm]
      have hp5 : 0 < gold (2, 1) := P5.hpos
      by_contra hc; push Not at hc
      have := mul_nonpos_of_nonneg_of_nonpos hp5.le hc
      linarith
    obtain ⟨k, hk⟩ := tot_pos_unit hε1 hεpos
    refine ⟨u * uscl k, uscl (-k) * d, ?_, ?_⟩
    · apply gold_injective
      rw [gold_nrdZ]
      push_cast
      rw [map_mul, coe_uscl, Quaternion.normSq_coe, ← gold_nrdZ, hε, gold_cm, hk, sq_zpow_phi]
      have : (φ ^ 2) ^ (-k) * (φ ^ 2) ^ k = 1 := by
        rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (pow_ne_zero 2 Real.goldenRatio_ne_zero))]
      calc (φ ^ 2) ^ (-k) * (gold (2, 1) * (φ ^ 2) ^ k) = gold (2, 1) * ((φ ^ 2) ^ (-k) * (φ ^ 2) ^ k) := by ring
        _ = gold (2, 1) := by rw [this, mul_one]
    · rw [mul_assoc, ← mul_assoc (uscl k), uscl_mul_neg, one_mul]; exact hxu
  · -- `N d = 25`: `2 + φ` itself
    right
    have hv : NI v = 1 := by
      have h := congrArg NI hqv
      rw [NI_mul, hNq, show NI d = 5 ^ 2 from hdi] at h
      omega
    obtain ⟨hev, -⟩ := inv_of_normN_one (normN_of_NI hv)
    set e := scl (conjZ (nrdZ v)) * hstar v
    have hde : d = e * scl P5.q := by rw [hqv, ← mul_assoc, hev, one_mul]
    exact ⟨u * e, by rw [hxu, hde, ← mul_assoc]; rfl⟩

theorem card_ram : (Tn (2, 1)).card = 120 * (5 + 1) := by
  have h := RH.IcosianPrimes.ncard_eq_Tn (2, 1)
  have hg : gold (2, 1) = 2 + φ := by simp [gold]
  rw [hg, RH.IcosianPrimes.count_ramified] at h
  exact h.symm

theorem exists_norm_ram : ∃ g : IR, nrdZ g = (2, 1) := by
  have h : 0 < (Tn (2, 1)).card := by rw [card_ram]; norm_num
  obtain ⟨g, hg⟩ := Finset.card_pos.1 h
  exact ⟨g, mem_Tn.1 hg⟩

theorem cover_ram (x : IR) (hx : DvdZ (2, 1) (nrdZ x)) : ∃ y g : IR, nrdZ g = (2, 1) ∧ x = y * g := by
  rcases gcd_cases_ram x hx with h | ⟨w, hw⟩
  · exact h
  · obtain ⟨g₀, hg₀⟩ := exists_norm_ram
    exact ⟨w * hstar g₀, g₀, hg₀, by rw [hw, mul_assoc, hstar_mul_self, hg₀]⟩

/-- **The data at the ramified prime `2 + φ`.** -/
theorem pd_ram : PData (2, 1) 5 where
  hpos := P5.hpos
  card := card_ram
  cover := cover_ram
  uniq := uniq_of_assoc (fun _ _ hg hg' => assoc_or_coprime P5 hg hg')

/-! ### The unit `φ⁻¹` -/

theorem nrdZ_uscl_neg : nrdZ (uscl (-1)) = (2, -1) := by
  apply gold_injective
  rw [gold_nrdZ, coe_uscl, Quaternion.normSq_coe]
  simp only [gold]
  push_cast
  have h := Real.goldenRatio_sq
  have hinv : φ⁻¹ = φ - 1 := by rw [Real.inv_goldenRatio, ← Real.one_sub_goldenConj]; ring
  rw [zpow_neg, zpow_one, hinv]
  linear_combination h

theorem nrdZ_uscl_one : nrdZ (uscl 1) = (1, 1) := by
  apply gold_injective
  rw [gold_nrdZ, coe_uscl, Quaternion.normSq_coe]
  simp only [gold, zpow_one]
  push_cast
  linear_combination Real.goldenRatio_sq

/-- **Multiplying by `φ⁻¹`**: `#T((2 − φ) ν) = #T(ν)`. -/
theorem card_unit_scale (z : Z2) : (Tn (cm (2, -1) z)).card = (Tn z).card := by
  classical
  have hinv : uscl 1 * uscl (-1) = 1 := uscl_mul_neg 1
  have hinv' : uscl (-1) * uscl 1 = 1 := by have := uscl_mul_neg (-1); rwa [neg_neg] at this
  have e : Tn (cm (2, -1) z) = (Tn z).image (fun x => uscl (-1) * x) := by
    ext y
    simp only [Finset.mem_image, mem_Tn]
    constructor
    · intro hy
      refine ⟨uscl 1 * y, ?_, by rw [← mul_assoc, hinv', one_mul]⟩
      rw [nrdZ_mul, hy, nrdZ_uscl_one, ← cm_assoc]
      have : cm (1, 1) (2, -1) = (1, 0) := by decide
      rw [this, cm_one_left]
    · rintro ⟨x, hx, rfl⟩
      rw [nrdZ_mul, hx, nrdZ_uscl_neg]
  rw [e, Finset.card_image_of_injective _ (fun a b h => by
    have := congrArg (fun t => uscl 1 * t) h
    simp only [← mul_assoc, hinv, one_mul] at this
    exact this)]

end RH.GoldenLadder

end
