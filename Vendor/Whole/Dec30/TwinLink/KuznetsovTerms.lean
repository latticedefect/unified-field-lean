import Vendor.Whole.Dec30.TwinLink.PhaseCoxeter
import Vendor.P2M.Sol.S_WeilStepanov_weil_stepanov

/-!
# Kuznetsov's second term against the Coxeter middles, and the terms at 3 and 5 that read them

Tom, 2026-12-30: "wire the second Kuznetsov term against the middles".

Kuznetsov's Kloosterman side at a pair `(m, n)` is `Σ_c S(m, n; c)/c · J(4π√(mn)/c)`. At a twin pair `(p, p + 2)` with middle `K`:

* **the first term** (`c = 1`, `S = 1`) has phase `−2π/K` (join 436), and its powers reach the hexagon of E8's Coxeter element always and the
  pentagon only at an identity middle (join 512);
* **the second term** (`c = 2`) has Kloosterman weight `S(p, p + 2; 2) = 1` at every twin pair (`kloost_two`: the two primes have the same
  parity) and phase `−π/K`, half the first (`second_phase`). Its turn is the square root of the first term's, and against the Coxeter
  element's 30th roots it reaches exactly what the first term reaches (`second_roots`): the second term adds nothing that tells the middles
  apart;
* the middle shows in the weights at the other primes of the Coxeter number `30 = 2 · 3 · 5`: **`S(p, p + 2; 3) = 2`** at every twin pair past
  `(3, 5)` (`kloost_three`: `3 ∣ K`, the hexagon's 3), and **`S(p, p + 2; 5)`** is `2 + 2 cos 72° = 1 + φ = φ²` at an identity middle and
  `4 cos 72° = 2(φ − 1) = 2/φ` at a pentagram middle or its reverse (`kloost_five_identity`, `kloost_five_pentagram`). With `ζ + ζ̄ = 2 cos 72°
  = φ − 1`, the value of E8's golden element (join 470), these are `2 + (ζ + ζ̄)` and `2 (ζ + ζ̄)`.

On the golden ladder: rung 7 `(29, 31)` has `S(·; 5) = φ²`, rungs 5 `(11, 13)` and 13 `(521, 523)` have `2/φ`.

**What was there**, used by name: `P2MW.S_WeilStepanov_weil_stepanov.Salt.Weil.kloosterman` (the Kloosterman sum over the units of `ZMod p`,
with Mathlib's `ZMod.stdAddChar`); `twin_phase` (join 436); `root_mem_powers_iff`, `IdentityMiddle`, `PentagramMiddle`, `ReverseMiddle`,
`twin_middle_coxeter`, `rung_middle_class`, `identity_middle_of` (joins 508, 512); `twin_middle_turn` (join 497); `cos_72` (join 431);
`wave_twin_link`.

* `std_val`, `units_five`, `two_cos_fifth`: the additive character, the units of `ZMod 5`, `e(1/5) + e(4/5) = 2 cos 72°`.
* **`kloost_two`**, **`kloost_three`**, **`kloost_five_identity`**, **`kloost_five_pentagram`**.
* **`second_phase`**, **`second_roots`**.
* **`kuznetsov_terms_chain`**: for every table wave, the twin link with these, on every twin pair past `(5, 7)` and on the ladder's twin rungs.

**Triviality check.** The Kloosterman sums at `c = 2, 3, 5` are finite sums over the units, evaluated term by term; `second_phase` is half of
`twin_phase`; `second_roots` is `root_mem_powers_iff` at `2K`. The content: the second term's phase sees the middles as the first does, and the
middle enters the Kuznetsov weights at `c = 5` as a golden number, `φ²` against `2/φ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell P2MW.S_WeilStepanov_weil_stepanov.Salt.Weil
open RH.BilliardBound (HeckeRec HeckeWave)

attribute [-instance] Classical.decEq Classical.propDecidable

local notation "φ" => goldenRatio

/-! ### Kloosterman sums at 2, 3 and 5 -/

theorem std_val {N : ℕ} [NeZero N] (j : ZMod N) :
    ZMod.stdAddChar j = Complex.exp (2 * ↑π * Complex.I * (j.val : ℂ) / (N : ℂ)) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

theorem cast_of_mod {c : ℕ} {p r : ℕ} (h : p % c = r) : (p : ZMod c) = (r : ZMod c) := by
  rw [← ZMod.natCast_mod, h]

/-- The units of `ZMod 5`: `1, 2, 3, 4`. -/
def u5two : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
def u5three : (ZMod 5)ˣ := ⟨3, 2, by decide, by decide⟩

theorem units_five : (Finset.univ : Finset (ZMod 5)ˣ) = {1, u5two, u5three, -1} := by decide

/-- `e(1/5) + e(4/5) = 2 cos 72°`. -/
theorem two_cos_fifth : Complex.exp (2 * ↑π * Complex.I * ((1 : ℕ) : ℂ) / ((5 : ℕ) : ℂ)) +
    Complex.exp (2 * ↑π * Complex.I * ((4 : ℕ) : ℂ) / ((5 : ℕ) : ℂ)) = 2 * ((Real.cos (2 * π / 5) : ℝ) : ℂ) := by
  have h4 : 2 * ↑π * Complex.I * ((4 : ℕ) : ℂ) / ((5 : ℕ) : ℂ) = -(↑(2 * π / 5) * Complex.I) + 2 * ↑π * Complex.I := by
    push_cast; ring
  have h1 : 2 * ↑π * Complex.I * ((1 : ℕ) : ℂ) / ((5 : ℕ) : ℂ) = ↑(2 * π / 5) * Complex.I := by push_cast; ring
  rw [h4, h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg, ← Complex.ofReal_cos]
  ring

/-- **The second term's Kloosterman weight is 1 at every twin pair**: `S(p, p + 2; 2) = 1`. -/
theorem kloost_two {p : ℕ} (hp : p % 2 = 1) : kloosterman (p : ZMod 2) ((p + 2 : ℕ) : ZMod 2) = 1 := by
  rw [cast_of_mod hp, cast_of_mod (show (p + 2) % 2 = 1 by omega)]
  unfold kloosterman
  have hu : (Finset.univ : Finset (ZMod 2)ˣ) = {1} := by decide
  rw [hu, Finset.sum_singleton]
  simp only [Units.val_one, inv_one, mul_one, Nat.cast_one]
  rw [std_val, show ((1 : ZMod 2) + 1).val = 0 from rfl]
  simp

/-- **`S(p, p + 2; 3) = 2`** when `3 ∣ p + 1`. -/
theorem kloost_three {p : ℕ} (h3 : (p + 1) % 3 = 0) : kloosterman (p : ZMod 3) ((p + 2 : ℕ) : ZMod 3) = 2 := by
  rw [cast_of_mod (show p % 3 = 2 by omega), cast_of_mod (show (p + 2) % 3 = 1 by omega)]
  unfold kloosterman
  have hu : (Finset.univ : Finset (ZMod 3)ˣ) = {1, -1} := by decide
  rw [hu, Finset.sum_pair (by decide)]
  simp only [Units.val_one, inv_one, mul_one, Units.val_neg, inv_neg, Nat.cast_one, Nat.cast_ofNat]
  rw [std_val, std_val, show ((2 : ZMod 3) + 1).val = 0 from rfl, show ((2 : ZMod 3) * -1 + 1 * -1).val = 0 from rfl]
  simp
  norm_num

/-- **At an identity middle, `S(p, p + 2; 5) = 1 + φ = φ²`.** -/
theorem kloost_five_identity {p : ℕ} (h5 : (p + 1) % 5 = 0) :
    kloosterman (p : ZMod 5) ((p + 2 : ℕ) : ZMod 5) = ((1 + φ : ℝ) : ℂ) := by
  rw [cast_of_mod (show p % 5 = 4 by omega), cast_of_mod (show (p + 2) % 5 = 1 by omega)]
  unfold kloosterman
  rw [units_five, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp only [u5two, u5three, Units.val_one, inv_one, mul_one, Units.val_neg, inv_neg, Units.inv_mk, Units.val_mk, Nat.cast_one,
    Nat.cast_ofNat]
  rw [std_val, std_val, std_val, std_val, show ((4 : ZMod 5) + 1).val = 0 from rfl, show ((4 : ZMod 5) * 2 + 1 * 3).val = 1 from rfl,
    show ((4 : ZMod 5) * 3 + 1 * 2).val = 4 from rfl, show ((4 : ZMod 5) * -1 + 1 * -1).val = 0 from rfl]
  have e := two_cos_fifth
  rw [cos_72] at e
  simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero] at *
  push_cast at e ⊢
  linear_combination e

/-- **At a pentagram middle or its reverse, `S(p, p + 2; 5) = 2(φ − 1) = 2/φ`.** -/
theorem kloost_five_pentagram {p : ℕ} (h5 : (p + 1) % 5 = 2 ∨ (p + 1) % 5 = 3) :
    kloosterman (p : ZMod 5) ((p + 2 : ℕ) : ZMod 5) = ((2 * (φ - 1) : ℝ) : ℂ) := by
  have e := two_cos_fifth
  rw [cos_72] at e
  rcases h5 with h | h
  · rw [cast_of_mod (show p % 5 = 1 by omega), cast_of_mod (show (p + 2) % 5 = 3 by omega)]
    unfold kloosterman
    rw [units_five, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [u5two, u5three, Units.val_one, inv_one, mul_one, Units.val_neg, inv_neg, Units.inv_mk, Units.val_mk, Nat.cast_one,
      Nat.cast_ofNat, one_mul]
    rw [std_val, std_val, std_val, std_val, show ((1 : ZMod 5) + 3).val = 4 from rfl, show ((2 : ZMod 5) + 3 * 3).val = 1 from rfl,
      show ((3 : ZMod 5) + 3 * 2).val = 4 from rfl, show ((-1 : ZMod 5) + 3 * -1).val = 1 from rfl]
    push_cast at e ⊢
    linear_combination 2 * e
  · rw [cast_of_mod (show p % 5 = 2 by omega), cast_of_mod (show (p + 2) % 5 = 4 by omega)]
    unfold kloosterman
    rw [units_five, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    simp only [u5two, u5three, Units.val_one, inv_one, mul_one, Units.val_neg, inv_neg, Units.inv_mk, Units.val_mk, Nat.cast_one,
      Nat.cast_ofNat]
    rw [std_val, std_val, std_val, std_val, show ((2 : ZMod 5) + 4).val = 1 from rfl, show ((2 : ZMod 5) * 2 + 4 * 3).val = 1 from rfl,
      show ((2 : ZMod 5) * 3 + 4 * 2).val = 4 from rfl, show ((2 : ZMod 5) * -1 + 4 * -1).val = 4 from rfl]
    push_cast at e ⊢
    linear_combination 2 * e

/-! ### The second term's phase -/

/-- **The second term's phase is half the first's**: `2π√(K² − 1)` stands within `π/(2K³)` below `2πK − π/K`, the phase `−π/K`. -/
theorem second_phase {K : ℝ} (hK : 2 ≤ K) :
    2 * π * K - π / K - π / K ^ 3 / 2 ≤ 2 * π * √(K ^ 2 - 1) ∧ 2 * π * √(K ^ 2 - 1) ≤ 2 * π * K - π / K := by
  have h := twin_phase hK
  have e1 : 2 * π / K = 2 * (π / K) := by ring
  rw [e1] at h
  constructor <;> nlinarith [h.1, h.2]

/-- **Against the Coxeter element's 30th roots the second term reaches what the first reaches.** -/
theorem second_roots {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h7 : 7 ≤ p) :
    ((∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / ((2 * (p + 1) : ℕ) : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / ((30 : ℕ) : ℂ))) ↔
      (∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / ((30 : ℕ) : ℂ)))) ∧
    ((∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / ((2 * (p + 1) : ℕ) : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / ((5 : ℕ) : ℂ))) ↔
      (∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / ((5 : ℕ) : ℂ)))) := by
  obtain ⟨h6, -⟩ := twin_middle_turn hp hq h7
  have hK : p + 1 ≠ 0 := by omega
  have hK2 : 2 * (p + 1) ≠ 0 := by omega
  rw [root_mem_powers_iff (by norm_num) hK2, root_mem_powers_iff (by norm_num) hK, root_mem_powers_iff (by norm_num) hK2,
    root_mem_powers_iff (by norm_num) hK]
  constructor <;> constructor <;> intro h <;> omega

/-! ### In the twin chain -/

/-- **Kuznetsov's terms at 1, 2, 3 and 5 against the Coxeter middles.** -/
theorem kuznetsov_terms_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    (∀ p : ℕ, p.Prime → (p + 2).Prime → 7 ≤ p →
      -- the second term: weight 1, phase half the first, the same Coxeter roots
      kloosterman (p : ZMod 2) ((p + 2 : ℕ) : ZMod 2) = 1 ∧
      (2 * π * ((p + 1 : ℕ) : ℝ) - π / ((p + 1 : ℕ) : ℝ) - π / ((p + 1 : ℕ) : ℝ) ^ 3 / 2 ≤ 2 * π * √(((p + 1 : ℕ) : ℝ) ^ 2 - 1) ∧
        2 * π * √(((p + 1 : ℕ) : ℝ) ^ 2 - 1) ≤ 2 * π * ((p + 1 : ℕ) : ℝ) - π / ((p + 1 : ℕ) : ℝ)) ∧
      ((∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / ((2 * (p + 1) : ℕ) : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / ((30 : ℕ) : ℂ))) ↔
        (∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / ((30 : ℕ) : ℂ)))) ∧
      -- the term at 3: weight 2
      kloosterman (p : ZMod 3) ((p + 2 : ℕ) : ZMod 3) = 2 ∧
      -- the term at 5: golden, by the middle
      ((IdentityMiddle (p + 1) ∧ kloosterman (p : ZMod 5) ((p + 2 : ℕ) : ZMod 5) = ((1 + φ : ℝ) : ℂ)) ∨
        ((PentagramMiddle (p + 1) ∨ ReverseMiddle (p + 1)) ∧
          kloosterman (p : ZMod 5) ((p + 2 : ℕ) : ZMod 5) = ((2 * (φ - 1) : ℝ) : ℂ)))) ∧
    -- the golden ladder: rung 7 at φ², rungs at m ≡ 5 (mod 8) at 2/φ
    (∀ m p : ℕ, Odd m → p.Prime → (p + 2).Prime → lucas m = p →
      (m % 8 = 7 ∧ kloosterman (p : ZMod 5) ((p + 2 : ℕ) : ZMod 5) = ((1 + φ : ℝ) : ℂ)) ∨
      (m % 8 = 5 ∧ kloosterman (p : ZMod 5) ((p + 2 : ℕ) : ZMod 5) = ((2 * (φ - 1) : ℝ) : ℂ))) ∧
    -- φ² and 2/φ
    (1 + φ = φ ^ 2 ∧ 2 * (φ - 1) = 2 / φ) := by
  refine ⟨wave_twin_link hw, fun p hp hq h7 => ?_, fun m p hm hp hq hL => ?_, ⟨by rw [goldenRatio_sq]; ring, ?_⟩⟩
  · have hodd : p % 2 = 1 := by
      have hp2 : p ≠ 2 := by omega
      exact Nat.odd_iff.1 (hp.odd_of_ne_two hp2)
    obtain ⟨h6, -⟩ := twin_middle_turn hp hq h7
    refine ⟨kloost_two hodd, second_phase (by push_cast; norm_cast; omega), (second_roots hp hq h7).1,
      kloost_three (by omega), ?_⟩
    rcases twin_middle_coxeter hp hq h7 with ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩
    · exact Or.inr ⟨Or.inl hm, kloost_five_pentagram (by omega)⟩
    · exact Or.inr ⟨Or.inr hm, kloost_five_pentagram (by omega)⟩
    · exact Or.inl ⟨hm, kloost_five_identity (by omega)⟩
  · rcases rung_middle_class hm hp hq hL with ⟨h8, h⟩ | ⟨h8, h⟩
    · exact Or.inr ⟨h8, kloost_five_pentagram (by omega)⟩
    · exact Or.inl ⟨h8, kloost_five_identity (by omega)⟩
  · rw [eq_div_iff goldenRatio_ne_zero]
    linear_combination 2 * goldenRatio_sq

end RH.TwinLink
