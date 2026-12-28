import Vendor.Whole.Dec27.Collatz.CycleIcosian
import Vendor.Whole.Dec27.Collatz.CycleLog

/-!
# The staircase of 2 and 3 goes on forever; at 5 it is periodic level by level

Tom, 2026-12-28: "so the 2 and 3 can go on forever the 5 makes it qausicrystal perodic", "Put it in Lean. 5-levels as nested ℤ²
lattices of index 4·5^(e−1), slope line meets ℤ² only at 0".

**What was there.** `RH.IcosianTower.two_order`: 2 has order `4 · 5ⁿ` mod `5^{n+1}`; `RH.Collatz.three_is_two_pow`: `3 ≡ 2^a` mod
every `5^e`; `five_pow_dvd_gap_iff`: `5^e ∣ 2^K − 3^m ⟺ K ≡ a m mod 4 · 5^{e−1}` for `K, m ≥ 0`; `tower_levels`
(`a_e = 3, 7, 7, 107, 607`); `RH.TwoLogs.two_pow_ne_three_pow'`; the heat `logForm K m = K log 2 − m log 3` (`CycleLog`). The
explainer's recipe for a quasicrystal (§48, `RH` `E8Fold`): a line of irrational slope across a grid, the grid points near it.

**The levels** (§1). For `N` prime to 6, `lev N` is the subgroup of `ℤ²` of the `(K, m)` with `2^K = 3^m` among the units mod `N`
(negative exponents allowed). For `K, m ≥ 0` it is `N ∣ 2^K − 3^m` (`mem_lev_nat_iff`). **`lev_mono`**: if `M ∣ N` then
`lev N ≤ lev M`. The 5-levels `fiveLevel e = lev (5^e)` are nested (**`fiveLevel_succ_le`**), of index `4 · 5ⁿ` at `e = n + 1`
(**`index_fiveLevel`**: the level is the kernel of `(K, m) ↦ K − a m mod 4 · 5ⁿ`), and they meet only at `0`
(**`fiveLevels_inter`**): a point on every level has `2^K 3^{−m} ≡ 1` mod every power of 5, so `2^{K⁺} 3^{m⁻} = 2^{K⁻} 3^{m⁺}`, and
by unique factorisation `K = m = 0` (`two_three_inj`).

**The slope line** (§2). **`slope_line`**: `K log 2 = m log 3` with `(K, m) ∈ ℤ²` only at `(0, 0)`; for `K, m ≥ 0` the heat
vanishes only there (`logForm_eq_zero_iff`).

**What it teaches.** At the real place the staircase of 2 and 3 is the grid points near a line through the origin that meets the
grid nowhere else: it never closes and never repeats, the explainer's quasicrystal with slope `log 3/log 2`. At the prime 5 the
same grid is a nested stack of lattices, each periodic with period `4 · 5^{e−1}`, shrinking to the origin: periodic at every level
and at no limit. A cycle needs a point near the line (`cycle_least_logForm`) at whatever depth in this stack its gap's 5-part puts
it. The slope is `log 3/log 2`, not golden: the 5 enters as the first prime a gap can have and through its tower, where the tree's
icosian tower lives (`RH.IcosianTower`).

**Triviality check.** `lev` is a kernel, nesting is reduction mod `M`, the index is a kernel of a map onto `ℤ/4·5ⁿ` through
`two_order`; the intersection and the slope line are unique factorisation of `2^a 3^b`. **Not here:** the other primes of the gap,
and any statement about how the near-line points distribute over the levels.
-/

set_option autoImplicit false

noncomputable section

namespace RH.Collatz

open Finset

/-! ## 1. The levels -/

/-- Unique factorisation for `2^a 3^b`. -/
theorem two_three_inj {a b c d : ℕ} (h : 2 ^ a * 3 ^ b = 2 ^ c * 3 ^ d) : a = c ∧ b = d := by
  have hcop : ∀ x y : ℕ, Nat.Coprime (2 ^ x) (3 ^ y) := fun x y => Nat.Coprime.pow x y (by norm_num)
  have hac : a ≤ c := by
    have : 2 ^ a ∣ 2 ^ c * 3 ^ d := ⟨3 ^ b, by rw [← h]⟩
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 ((hcop a d).dvd_of_dvd_mul_right this)
  have hca : c ≤ a := by
    have : 2 ^ c ∣ 2 ^ a * 3 ^ b := ⟨3 ^ d, by rw [h]⟩
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 ((hcop c b).dvd_of_dvd_mul_right this)
  have hac' : a = c := le_antisymm hac hca
  subst hac'
  refine ⟨rfl, Nat.pow_right_injective (by norm_num : 2 ≤ 3) ?_⟩
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num : 0 < 2) a) h

/-- **The level of `N`**: the `(K, m) ∈ ℤ²` with `2^K = 3^m` among the units mod `N`. -/
def lev (N : ℕ) (h2 : Nat.Coprime 2 N) (h3 : Nat.Coprime 3 N) : AddSubgroup (ℤ × ℤ) where
  carrier := {p | (ZMod.unitOfCoprime 2 h2) ^ p.1 = (ZMod.unitOfCoprime 3 h3) ^ p.2}
  add_mem' := by
    rintro ⟨K, m⟩ ⟨K', m'⟩ h h'
    change (ZMod.unitOfCoprime 2 h2) ^ K = (ZMod.unitOfCoprime 3 h3) ^ m at h
    change (ZMod.unitOfCoprime 2 h2) ^ K' = (ZMod.unitOfCoprime 3 h3) ^ m' at h'
    change (ZMod.unitOfCoprime 2 h2) ^ (K + K') = (ZMod.unitOfCoprime 3 h3) ^ (m + m')
    rw [zpow_add, zpow_add, h, h']
  zero_mem' := by
    change (ZMod.unitOfCoprime 2 h2) ^ (0 : ℤ) = (ZMod.unitOfCoprime 3 h3) ^ (0 : ℤ)
    simp
  neg_mem' := by
    rintro ⟨K, m⟩ h
    change (ZMod.unitOfCoprime 2 h2) ^ K = (ZMod.unitOfCoprime 3 h3) ^ m at h
    change (ZMod.unitOfCoprime 2 h2) ^ (-K) = (ZMod.unitOfCoprime 3 h3) ^ (-m)
    rw [zpow_neg, zpow_neg, h]

theorem mem_lev {N : ℕ} {h2 : Nat.Coprime 2 N} {h3 : Nat.Coprime 3 N} (p : ℤ × ℤ) :
    p ∈ lev N h2 h3 ↔ (ZMod.unitOfCoprime 2 h2) ^ p.1 = (ZMod.unitOfCoprime 3 h3) ^ p.2 := Iff.rfl

/-- **For `K, m ≥ 0` the level is the divisibility of the gap**: `(K, m) ∈ lev N ⟺ N ∣ 2^K − 3^m`. -/
theorem mem_lev_nat_iff {N : ℕ} {h2 : Nat.Coprime 2 N} {h3 : Nat.Coprime 3 N} (K m : ℕ) :
    ((K : ℤ), (m : ℤ)) ∈ lev N h2 h3 ↔ (N : ℤ) ∣ 2 ^ K - 3 ^ m := by
  rw [mem_lev, zpow_natCast, zpow_natCast, Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]

/-- **The levels are nested**: `M ∣ N` gives `lev N ≤ lev M`. -/
theorem lev_mono {M N : ℕ} (hMN : M ∣ N) {h2 : Nat.Coprime 2 N} {h3 : Nat.Coprime 3 N} {h2' : Nat.Coprime 2 M}
    {h3' : Nat.Coprime 3 M} : lev N h2 h3 ≤ lev M h2' h3' := by
  intro p hp
  rw [mem_lev] at hp ⊢
  let φ := Units.map (ZMod.castHom hMN (ZMod M)).toMonoidHom
  have e2 : φ (ZMod.unitOfCoprime 2 h2) = ZMod.unitOfCoprime 2 h2' := by
    ext
    show (ZMod.castHom hMN (ZMod M)) ((ZMod.unitOfCoprime 2 h2 : (ZMod N)ˣ) : ZMod N) = _
    rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, map_natCast]
  have e3 : φ (ZMod.unitOfCoprime 3 h3) = ZMod.unitOfCoprime 3 h3' := by
    ext
    show (ZMod.castHom hMN (ZMod M)) ((ZMod.unitOfCoprime 3 h3 : (ZMod N)ˣ) : ZMod N) = _
    rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, map_natCast]
  have := congrArg φ hp
  rwa [map_zpow, map_zpow, e2, e3] at this

theorem coprime_two_pow_five (e : ℕ) : Nat.Coprime 2 (5 ^ e) := Nat.Coprime.pow_right e (by norm_num)
theorem coprime_three_pow_five (e : ℕ) : Nat.Coprime 3 (5 ^ e) := Nat.Coprime.pow_right e (by norm_num)

/-- **The 5-level `e`**: `2^K = 3^m` mod `5^e`. -/
def fiveLevel (e : ℕ) : AddSubgroup (ℤ × ℤ) := lev (5 ^ e) (coprime_two_pow_five e) (coprime_three_pow_five e)

/-- For `K, m ≥ 0`: `(K, m)` is on the 5-level `e` exactly when `5^e ∣ 2^K − 3^m`. -/
theorem mem_fiveLevel_nat_iff (e K m : ℕ) : ((K : ℤ), (m : ℤ)) ∈ fiveLevel e ↔ (5 : ℤ) ^ e ∣ 2 ^ K - 3 ^ m := by
  rw [fiveLevel, mem_lev_nat_iff]; push_cast; rfl

/-- **The 5-levels are nested.** -/
theorem fiveLevel_succ_le (e : ℕ) : fiveLevel (e + 1) ≤ fiveLevel e :=
  lev_mono (pow_dvd_pow 5 (Nat.le_succ e))

/-- **The 5-level `n + 1` has index `4 · 5ⁿ` in `ℤ²`.** -/
theorem index_fiveLevel (n : ℕ) : (fiveLevel (n + 1)).index = 4 * 5 ^ n := by
  set u2 := ZMod.unitOfCoprime 2 (coprime_two_pow_five (n + 1))
  set u3 := ZMod.unitOfCoprime 3 (coprime_three_pow_five (n + 1))
  obtain ⟨a, ha⟩ := three_is_two_pow (n + 1)
  have h3a : u3 = u2 ^ (a : ℤ) := by
    ext
    rw [zpow_natCast, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ a - 3) (5 ^ (n + 1))).2 (by exact_mod_cast ha)
    push_cast at h
    rw [sub_eq_zero] at h
    exact_mod_cast h.symm
  have hord : orderOf u2 = 4 * 5 ^ n := by
    rw [← orderOf_units, ZMod.coe_unitOfCoprime]
    push_cast
    exact RH.IcosianTower.two_order n
  set q := 4 * 5 ^ n
  let g : ℤ × ℤ →+ ZMod q :=
    { toFun := fun p => ((p.1 - a * p.2 : ℤ) : ZMod q)
      map_zero' := by simp
      map_add' := fun p p' => by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring }
  have hker : fiveLevel (n + 1) = g.ker := by
    ext p
    rw [AddMonoidHom.mem_ker]
    show u2 ^ p.1 = u3 ^ p.2 ↔ ((p.1 - a * p.2 : ℤ) : ZMod q) = 0
    rw [h3a, ← zpow_mul, ← mul_inv_eq_one, ← zpow_neg, ← zpow_add, ← orderOf_dvd_iff_zpow_eq_one, hord,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor <;> intro h <;> [convert h using 1; convert h using 1] <;> ring
  have hsurj : Function.Surjective g := by
    intro z
    obtain ⟨t, rfl⟩ := ZMod.intCast_surjective z
    exact ⟨(t, 0), by simp [g]⟩
  rw [hker, AddSubgroup.index_ker, AddMonoidHom.range_eq_top.2 hsurj]
  simp [q]

/-- **The 5-levels meet only at `0`.** -/
theorem fiveLevels_inter (p : ℤ × ℤ) (h : ∀ e, p ∈ fiveLevel e) : p = 0 := by
  obtain ⟨K, m⟩ := p
  set K₁ := K.toNat
  set K₂ := (-K).toNat
  set m₁ := m.toNat
  set m₂ := (-m).toNat
  have hK : K = (K₁ : ℤ) - K₂ := (Int.toNat_sub_toNat_neg K).symm
  have hm : m = (m₁ : ℤ) - m₂ := (Int.toNat_sub_toNat_neg m).symm
  set A := 2 ^ K₁ * 3 ^ m₂
  set B := 2 ^ K₂ * 3 ^ m₁
  have hdvd : ∀ e, (5 : ℤ) ^ e ∣ (A : ℤ) - B := by
    intro e
    have he := h e
    rw [fiveLevel, mem_lev] at he
    simp only at he
    rw [hK, hm, zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast, ← div_eq_mul_inv,
      ← div_eq_mul_inv, div_eq_div_iff_mul_eq_mul, Units.ext_iff] at he
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime] at he
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ((A : ℤ) - B) (5 ^ e)).1 (by
      push_cast [A, B]
      rw [sub_eq_zero]
      push_cast at he
      linear_combination he)
    exact_mod_cast h0
  have hAB : (A : ℤ) - B = 0 := by
    have h5 := hdvd ((A : ℤ) - B).natAbs
    refine Int.eq_zero_of_abs_lt_dvd h5 ?_
    have : ((A : ℤ) - B).natAbs < 5 ^ ((A : ℤ) - B).natAbs := Nat.lt_pow_self (by norm_num)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast this
  have hAB' : A = B := by omega
  obtain ⟨hk, hm'⟩ := two_three_inj (a := K₁) (b := m₂) (c := K₂) (d := m₁) hAB'
  have h1 : K = 0 := by rw [hK, hk]; ring
  have h2 : m = 0 := by rw [hm, hm']; ring
  rw [h1, h2]; rfl

/-! ## 2. The slope line -/

/-- **The slope line meets `ℤ²` only at `0`**: `K log 2 = m log 3` only for `K = m = 0`. -/
theorem slope_line (K m : ℤ) (h : (K : ℝ) * Real.log 2 = m * Real.log 3) : K = 0 ∧ m = 0 := by
  have e : (2 : ℝ) ^ K = 3 ^ m := by
    have h1 : Real.log ((2 : ℝ) ^ K) = Real.log ((3 : ℝ) ^ m) := by rw [Real.log_zpow, Real.log_zpow, h]
    exact Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) h1
  set K₁ := K.toNat
  set K₂ := (-K).toNat
  set m₁ := m.toNat
  set m₂ := (-m).toNat
  have hK : K = (K₁ : ℤ) - K₂ := (Int.toNat_sub_toNat_neg K).symm
  have hm : m = (m₁ : ℤ) - m₂ := (Int.toNat_sub_toNat_neg m).symm
  rw [hK, hm, zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, zpow_natCast,
    zpow_natCast, div_eq_div_iff (by positivity) (by positivity)] at e
  have e' : 2 ^ K₁ * 3 ^ m₂ = 2 ^ K₂ * 3 ^ m₁ := by
    have : ((2 ^ K₁ * 3 ^ m₂ : ℕ) : ℝ) = ((2 ^ K₂ * 3 ^ m₁ : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  obtain ⟨hk, hm'⟩ := two_three_inj e'
  exact ⟨by rw [hK, hk]; ring, by rw [hm, hm']; ring⟩

/-- **The heat of the staircase vanishes only at the origin.** -/
theorem logForm_eq_zero_iff (K m : ℕ) : logForm K m = 0 ↔ K = 0 ∧ m = 0 := by
  constructor
  · intro h
    have := slope_line K m (by rw [logForm, sub_eq_zero] at h; exact_mod_cast h)
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  · rintro ⟨rfl, rfl⟩
    simp [logForm]

end RH.Collatz
