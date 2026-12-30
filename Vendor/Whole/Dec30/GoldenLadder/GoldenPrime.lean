import Vendor.Whole.Dec30.GoldenLadder.Icosians
import Vendor.Whole.Dec30.GoldenLadder.SplitCount

/-!
# A prime of `ℤ[φ]` above a split prime, division by it, and the totally positive units

**What the tree had**, used here by name: the reading `rdp r` of `ℤ[φ]` modulo a prime and its rules (`rdp_add`, `rdp_cm`, in
`SplitCount.lean`); the norm and the conjugate of `ℤ[φ]` (`normN`, `conjZ`, `gold'`, in `Icosians.lean`); quadratic reciprocity
(Mathlib's `ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one`, as the tree's `GoldenIcosian.chi5_nat_eq_one_iff_vendored` uses it).

* `exists_root`: for `p ≡ ±1 (mod 5)` the equation `x² = x + 1` has a root modulo `p`.
* `normN_mod`: `N(z) = rd_r(z) · rd_{1−r}(z)` modulo `p`.
* **`exists_prime_elem`**: an element `q` of `ℤ[φ]` with `N(q) = p`, vanishing at `r`, positive at both real places (Thue's
  pigeonhole, then `|N| < 2p` and `N ≠ 0`).
* **`zdiv`**: an element that vanishes at `r` is a multiple of `q`.
* **`tot_pos_unit`**: a unit of `ℤ[φ]` positive at the first place is an integer power of `φ²` there.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GoldenLadder

open GoldenIcosian RH.SeedShell Real

local notation "φ" => goldenRatio
local notation "ψ" => goldenConj

/-! ### The root modulo `p` -/

theorem exists_root (p : ℕ) [hp : Fact p.Prime] (h5 : p % 5 = 1 ∨ p % 5 = 4) : ∃ r : ZMod p, r ^ 2 = r + 1 := by
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 this)
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hrec := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by norm_num) hp2
  have hsq : IsSquare ((p : ℕ) : ZMod 5) := by
    rw [← ZMod.natCast_mod p 5]
    rcases h5 with h | h <;> rw [h]
    · exact ⟨1, by norm_num⟩
    · exact ⟨2, by norm_num⟩
  obtain ⟨s, hs⟩ := hrec.1 hsq
  refine ⟨(1 + s) / 2, ?_⟩
  have hs' : s ^ 2 = 5 := by rw [sq, ← hs]; norm_num
  field_simp
  linear_combination hs'

theorem rdp_conjZ {p : ℕ} (r : ZMod p) (z : Z2) : rdp (1 - r) (conjZ z) = rdp r z := by
  simp only [rdp, conjZ]; push_cast; ring

/-- **The norm modulo `p` is the product of the two readings.** -/
theorem normN_mod {p : ℕ} {r : ZMod p} (hr : r ^ 2 = r + 1) (z : Z2) : ((normN z : ℤ) : ZMod p) = rdp r z * rdp (1 - r) z := by
  simp only [normN, rdp]; push_cast; linear_combination ((z.2 : ZMod p) ^ 2) * hr

/-- `m² = 5 n²` only for `n = 0`. -/
theorem five_sq {m n : ℤ} (h : m ^ 2 = 5 * n ^ 2) : n = 0 := by
  by_contra hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h' : ((m : ℝ) / n) ^ 2 = 5 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hn')]; exact_mod_cast h
  have h5 : √5 = |(m : ℝ) / n| := by rw [← h', Real.sqrt_sq_eq_abs]
  have hi : Irrational √5 := by simpa using Nat.prime_five.irrational_sqrt
  exact hi ⟨|(m : ℚ) / n|, by rw [h5]; push_cast; rfl⟩

theorem normN_eq_zero {z : Z2} (h : normN z = 0) : z = 0 := by
  have h4 : (2 * z.1 + z.2) ^ 2 = 5 * z.2 ^ 2 := by simp only [normN] at h; linear_combination 4 * h
  have hb := five_sq h4
  have ha : z.1 = 0 := by rw [hb] at h4; nlinarith
  exact Prod.ext ha hb

theorem normN_neg (z : Z2) : normN (-z) = normN z := by simp only [normN, Prod.fst_neg, Prod.snd_neg]; ring

theorem gold_neg (z : Z2) : gold (-z) = -gold z := by simp only [gold, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

theorem gold'_neg (z : Z2) : gold' (-z) = -gold' z := by simp only [gold', Prod.fst_neg, Prod.snd_neg]; push_cast; ring

theorem rdp_neg' {p : ℕ} (r : ZMod p) (z : Z2) : rdp r (-z) = -rdp r z := by
  simp only [rdp, Prod.fst_neg, Prod.snd_neg]; push_cast; ring

/-! ### An element of norm `p` -/

/-- **A prime element above `p`**: `N(q) = p`, `q` vanishes at `r`, and `q` is positive at both real places. -/
theorem exists_prime_elem (p : ℕ) [hp : Fact p.Prime] {r : ZMod p} (hr : r ^ 2 = r + 1) :
    ∃ q : Z2, normN q = p ∧ rdp r q = 0 ∧ 0 < gold q ∧ 0 < gold' q := by
  set k := Nat.sqrt p with hk
  have hk2 : k * k ≤ p := Nat.sqrt_le p
  have hk3 : p < (k + 1) * (k + 1) := Nat.lt_succ_sqrt p
  have hkp : k * k < p := by
    rcases (Nat.lt_or_eq_of_le hk2) with h | h
    · exact h
    · exfalso
      have := hp.out
      rw [← h, Nat.prime_mul_iff] at this
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (rw [h2] at h1; exact Nat.not_prime_one h1)
  -- pigeonhole
  let f : Fin (k + 1) × Fin (k + 1) → ZMod p := fun ij => ((ij.1 : ℕ) : ZMod p) + ((ij.2 : ℕ) : ZMod p) * r
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (k + 1) × Fin (k + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]; exact hk3
  obtain ⟨⟨i, j⟩, ⟨i', j'⟩, hne, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  set a : ℤ := (i : ℕ) - (i' : ℕ) with ha
  set b : ℤ := (j : ℕ) - (j' : ℕ) with hb
  have hab : (a, b) ≠ (0, 0) := by
    intro h
    apply hne
    simp only [Prod.mk.injEq] at h
    have hi : (i : ℕ) = i' := by omega
    have hj : (j : ℕ) = j' := by omega
    rw [Prod.mk.injEq]; exact ⟨Fin.ext hi, Fin.ext hj⟩
  have hrd : rdp r (a, b) = 0 := by
    simp only [rdp, ha, hb]; push_cast
    have : ((i : ℕ) : ZMod p) + ((j : ℕ) : ZMod p) * r = ((i' : ℕ) : ZMod p) + ((j' : ℕ) : ZMod p) * r := hf
    linear_combination this
  have hia : |a| ≤ k := by have := i.2; have := i'.2; rw [ha, abs_le]; omega
  have hjb : |b| ≤ k := by have := j.2; have := j'.2; rw [hb, abs_le]; omega
  have hdvd : (p : ℤ) ∣ normN (a, b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, normN_mod hr, hrd, zero_mul]
  have hne0 : normN (a, b) ≠ 0 := fun h => hab (normN_eq_zero h)
  have hbound : |normN (a, b)| < 2 * p := by
    have ha2 : a ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [abs_nonneg a, sq_abs a]
    have hb2 : b ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith [abs_nonneg b, sq_abs b]
    have hkp' : (k : ℤ) ^ 2 < p := by exact_mod_cast (show k ^ 2 < p by rw [sq]; exact hkp)
    rw [abs_lt]; simp only [normN]
    constructor <;> nlinarith [sq_nonneg (2 * a + b), sq_nonneg (a - 2 * b)]
  obtain ⟨c, hc⟩ := hdvd
  have hc1 : c = 1 ∨ c = -1 := by
    have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
    rw [hc] at hbound hne0
    have : |c| < 2 := by
      rw [abs_mul, abs_of_pos hp0] at hbound; nlinarith [abs_nonneg c]
    have hc0 : c ≠ 0 := by rintro rfl; simp at hne0
    rw [abs_lt] at this; omega
  -- normalise the norm to `p`
  obtain ⟨z, hz, hzr⟩ : ∃ z : Z2, normN z = p ∧ rdp r z = 0 := by
    rcases hc1 with rfl | rfl
    · exact ⟨(a, b), by rw [hc]; ring, hrd⟩
    · refine ⟨cm (0, 1) (a, b), ?_, ?_⟩
      · rw [normN_cm, hc]; simp [normN]
      · rw [rdp_cm hr, hrd, mul_zero]
  have hgg : gold z * gold' z = p := by rw [gold_mul_gold', hz]; norm_cast
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  by_cases hpos : 0 < gold z
  · refine ⟨z, hz, hzr, hpos, ?_⟩
    by_contra h; push Not at h; nlinarith
  · push Not at hpos
    refine ⟨-z, by rw [normN_neg, hz], by rw [rdp_neg', hzr, neg_zero], ?_, ?_⟩
    · rw [gold_neg]
      have : gold z ≠ 0 := fun h0 => by rw [h0, zero_mul] at hgg; linarith
      exact neg_pos.2 (lt_of_le_of_ne hpos this)
    · rw [gold'_neg]
      have : gold z ≠ 0 := fun h0 => by rw [h0, zero_mul] at hgg; linarith
      nlinarith [lt_of_le_of_ne hpos this]

/-! ### Division by the prime element -/

/-- **An element that vanishes at `r` is a multiple of `q`.** -/
theorem zdiv (p : ℕ) [hp : Fact p.Prime] (hp5 : p ≠ 5) {r : ZMod p} (hr : r ^ 2 = r + 1) {q : Z2} (hq : normN q = p)
    (hq0 : rdp r q = 0) {z : Z2} (hz : rdp r z = 0) : ∃ w : Z2, z = cm q w := by
  set y := cm (conjZ q) z with hy
  have h1 : rdp r y = 0 := by rw [hy, rdp_cm hr, hz, mul_zero]
  have hr' : (1 - r) ^ 2 = (1 - r) + 1 := by linear_combination hr
  have h2 : rdp (1 - r) y = 0 := by rw [hy, rdp_cm hr', rdp_conjZ, hq0, zero_mul]
  have h5 : (5 : ZMod p) ≠ 0 := by
    intro h
    have : ((5 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_five).1 this)
  have hsq : (2 * r - 1) ^ 2 = 5 := by linear_combination 4 * hr
  have h2r : 2 * r - 1 ≠ 0 := fun h => h5 (by rw [← hsq, h]; ring)
  simp only [rdp] at h1 h2
  have hy2 : ((y.2 : ℤ) : ZMod p) = 0 := by
    have : ((y.2 : ℤ) : ZMod p) * (2 * r - 1) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 this).resolve_right h2r
  have hy1 : ((y.1 : ℤ) : ZMod p) = 0 := by rw [hy2, zero_mul, add_zero] at h1; exact h1
  obtain ⟨k1, hk1⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hy1
  obtain ⟨k2, hk2⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 hy2
  refine ⟨(k1, k2), ?_⟩
  have key : cm q y = cm ((p : ℤ), 0) z := by rw [hy, ← cm_assoc, cm_conjZ, hq]
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have e1 := congrArg Prod.fst key
  have e2 := congrArg Prod.snd key
  simp only [cm] at e1 e2
  rw [hk1, hk2] at e1 e2
  apply Prod.ext
  · simp only [cm]
    apply mul_left_cancel₀ hp0
    linear_combination -e1
  · simp only [cm]
    apply mul_left_cancel₀ hp0
    linear_combination -e2

/-! ### The totally positive units -/

theorem shift_unit : ∀ k : ℤ, ∀ z : Z2, ∃ z' : Z2, gold z' = (φ ^ 2) ^ k * gold z ∧ gold' z' = (ψ ^ 2) ^ k * gold' z := by
  intro k
  induction k using Int.induction_on with
  | zero => intro z; exact ⟨z, by simp, by simp⟩
  | succ n ih =>
    intro z
    obtain ⟨z', h1, h2⟩ := ih z
    refine ⟨(z'.1 + z'.2, z'.1 + 2 * z'.2), ?_, ?_⟩
    · rw [zpow_add_one₀ (pow_ne_zero 2 goldenRatio_ne_zero)]
      have : gold (z'.1 + z'.2, z'.1 + 2 * z'.2) = φ ^ 2 * gold z' := by
        simp only [gold]; push_cast
        linear_combination (-(z'.2 : ℝ) * φ - z'.1 - z'.2) * goldenRatio_sq
      rw [this, h1]; ring
    · rw [zpow_add_one₀ (pow_ne_zero 2 goldenConj_ne_zero)]
      have : gold' (z'.1 + z'.2, z'.1 + 2 * z'.2) = ψ ^ 2 * gold' z' := by
        simp only [gold']; push_cast
        linear_combination (-(z'.2 : ℝ) * ψ - z'.1 - z'.2) * goldenConj_sq
      rw [this, h2]; ring
  | pred n ih =>
    intro z
    obtain ⟨z', h1, h2⟩ := ih z
    refine ⟨(2 * z'.1 - z'.2, z'.2 - z'.1), ?_, ?_⟩
    · rw [zpow_sub_one₀ (pow_ne_zero 2 goldenRatio_ne_zero)]
      have key : φ ^ 2 * gold (2 * z'.1 - z'.2, z'.2 - z'.1) = gold z' := by
        simp only [gold]; push_cast
        linear_combination (((z'.2 : ℝ) - z'.1) * φ + z'.1) * goldenRatio_sq
      have hne : φ ^ 2 ≠ 0 := pow_ne_zero 2 goldenRatio_ne_zero
      rw [(eq_inv_mul_iff_mul_eq₀ hne).2 key, h1]; ring
    · rw [zpow_sub_one₀ (pow_ne_zero 2 goldenConj_ne_zero)]
      have key : ψ ^ 2 * gold' (2 * z'.1 - z'.2, z'.2 - z'.1) = gold' z' := by
        simp only [gold']; push_cast
        linear_combination (((z'.2 : ℝ) - z'.1) * ψ + z'.1) * goldenConj_sq
      have hne : ψ ^ 2 ≠ 0 := pow_ne_zero 2 goldenConj_ne_zero
      rw [(eq_inv_mul_iff_mul_eq₀ hne).2 key, h2]; ring

/-- **A unit of `ℤ[φ]` positive at the first place is a power of `φ²` there.** -/
theorem tot_pos_unit {ε : Z2} (h1 : normN ε = 1) (hpos : 0 < gold ε) : ∃ k : ℤ, gold ε = (φ ^ 2) ^ k := by
  have hφ := goldenRatio_pos
  have hφ2 : 1 < φ ^ 2 := by nlinarith [one_lt_goldenRatio]
  have hφ20 : 0 < φ ^ 2 := by positivity
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow hpos hφ2
  refine ⟨n, ?_⟩
  obtain ⟨z, hz1, hz2⟩ := shift_unit (-n) ε
  have hgg : gold ε * gold' ε = 1 := by rw [gold_mul_gold', h1]; norm_num
  have hpq : φ ^ 2 * ψ ^ 2 = 1 := by rw [← mul_pow, goldenRatio_mul_goldenConj]; norm_num
  have hzz : gold z * gold' z = 1 := by
    rw [hz1, hz2]
    have : (φ ^ 2) ^ (-n) * gold ε * ((ψ ^ 2) ^ (-n) * gold' ε) = (φ ^ 2 * ψ ^ 2) ^ (-n) * (gold ε * gold' ε) := by
      rw [mul_zpow]; ring
    rw [this, hpq, hgg, one_zpow, one_mul]
  have hc : (φ ^ 2) ^ (-n) * (φ ^ 2) ^ n = 1 := by rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hφ20.ne')]
  have hcpos : 0 < (φ ^ 2) ^ (-n) := zpow_pos hφ20 _
  have hu1 : 1 ≤ gold z :=
    calc (1 : ℝ) = (φ ^ 2) ^ (-n) * (φ ^ 2) ^ n := hc.symm
      _ ≤ (φ ^ 2) ^ (-n) * gold ε := mul_le_mul_of_nonneg_left hn1 hcpos.le
      _ = gold z := hz1.symm
  have hu2 : gold z < φ ^ 2 := by
    have e : (φ ^ 2) ^ (-n) * (φ ^ 2) ^ (n + 1) = φ ^ 2 := by rw [zpow_add_one₀ hφ20.ne', ← mul_assoc, hc, one_mul]
    calc gold z = (φ ^ 2) ^ (-n) * gold ε := hz1
      _ < (φ ^ 2) ^ (-n) * (φ ^ 2) ^ (n + 1) := mul_lt_mul_of_pos_left hn2 hcpos
      _ = φ ^ 2 := e
  have hu0 : 0 < gold z := by linarith
  have hu' : gold' z = 1 / gold z := by rw [eq_div_iff hu0.ne']; linear_combination hzz
  have hdiff : (z.2 : ℝ) * (φ - ψ) = gold z - gold' z := by simp only [gold, gold']; ring
  have hpm : 0 < φ - ψ := by have := goldenConj_neg; linarith
  have hlow : 0 ≤ gold z - gold' z := by
    rw [hu']; rw [sub_nonneg, div_le_iff₀ hu0]; nlinarith
  have hψ2 : ψ ^ 2 = 1 / φ ^ 2 := by rw [eq_div_iff hφ20.ne']; linear_combination hpq
  have hdif2 : φ - ψ = φ ^ 2 - ψ ^ 2 := by
    linear_combination (ψ - φ) * goldenRatio_add_goldenConj + goldenConj_sq - goldenRatio_sq
  have hhigh : gold z - gold' z < φ - ψ := by
    rw [hu', hdif2, hψ2]
    have h3 : 1 / φ ^ 2 < 1 / gold z := one_div_lt_one_div_of_lt hu0 hu2
    linarith
  have hz20 : z.2 = 0 := by
    have h0 : (0 : ℝ) ≤ z.2 := by
      by_contra h; push Not at h; nlinarith
    have h1' : (z.2 : ℝ) < 1 := by
      by_contra h; push Not at h; nlinarith
    have a : (0 : ℤ) ≤ z.2 := by exact_mod_cast h0
    have b : z.2 < 1 := by exact_mod_cast h1'
    omega
  have heq : gold z = gold' z := by simp only [gold, gold', hz20]; simp
  have hu_one : gold z = 1 := by
    rw [hu', eq_div_iff hu0.ne'] at heq
    nlinarith
  rw [hz1] at hu_one
  have : gold ε = (φ ^ 2) ^ n * ((φ ^ 2) ^ (-n) * gold ε) := by
    rw [← mul_assoc, mul_comm ((φ ^ 2) ^ n), hc, one_mul]
  rw [this, hu_one, mul_one]

end RH.GoldenLadder

end
