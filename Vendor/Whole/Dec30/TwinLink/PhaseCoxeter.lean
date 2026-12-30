import Vendor.Whole.Dec30.TwinLink.RungCoxeter

/-!
# The Kuznetsov phase at a twin pair against its Coxeter middle: the hexagon always, the pentagon only at the identity

Tom, 2026-12-30: "wire the Coxeter middles into the Kuznetsov phases".

At a twin pair with middle `K`, Kuznetsov's first term `4π√(p(p + 2)) = 4π√(K² − 1)` sits within `π/K³` below `4πK − 2π/K` (`twin_phase`):
its phase is `−2π/K`, the turn `e^{−2πi/K}`. E8's Coxeter element turns by `2π/30` and splits as its order-6 right factor `ω` (the sixth turn,
real part `cos 60°`) and its order-5 left factor `ζ` (the fifth turn, real part `cos 72°`) (joins 470, 472). The powers of the phase turn meet
these in the `gcd(K, 30)`-th roots of unity (`root_mem_powers_iff`):

* every twin middle is a multiple of 6, so `K/6` phase turns make the sixth turn, the hexagon of `ω`, at every twin pair;
* at an identity middle (`30 ∣ K`) `K/30` phase turns make one Coxeter turn and `K/5` make the fifth turn: the phase reaches the pentagon of
  `ζ` and the whole Coxeter element;
* at a pentagram middle or its reverse (`K ≡ 12, 18 mod 30`) no number of phase turns makes a Coxeter turn or the fifth turn: the phase
  reaches the hexagon and misses the pentagon, which is where the Coxeter power stays a pentagram turn.

On the golden ladder: rung 7 (`K = 30`) has the phase equal to minus one Coxeter turn (`rung_seven_coxeter`); rungs 5 and 13 (`K = 12, 522`)
have phases whose 2nd and 87th powers are the sixth turn, and no power a Coxeter turn.

**What was there**, used by name: `twin_phase` (join 436); `twin_middle_coxeter`, `rung_middle_class`, `PentagramMiddle`, `ReverseMiddle`,
`IdentityMiddle` (join 508); `rung_seven_coxeter`, `ladder_phases` (join 465); `fifth_is_turn` (join 431); `wave_twin_link`; Mathlib's
`Complex.isPrimitiveRoot_exp`, `IsPrimitiveRoot.dvd_of_pow_eq_one`.

* **`root_mem_powers_iff`**: `e^{2πi/a}` is a power of `e^{2πi/K}` iff `a ∣ K`; `root_pow_div`: then it is the `K/a`-th power.
* `omega6_re`, `zeta5_re`: `Re ω = cos(2π/6)`, `Re ζ = cos(2π/5)`.
* **`phase_coxeter_middle`**: at every twin pair past `(5, 7)`, the phase bound, the hexagon reached, and either (identity middle) the Coxeter
  turn and the fifth turn reached, or (pentagram middle or reverse) neither.
* **`rung_phase_coxeter`**, **`phase_coxeter_chain`**: on the golden ladder and in the twin chain.

**Triviality check.** `root_mem_powers_iff` is the structure of the roots of unity; the twin side is `twin_phase` and `twin_middle_coxeter`.
The content is the reading: which factor of E8's Coxeter element a twin pair's Kuznetsov phase can reach is fixed by its Coxeter middle.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinLink

open Real GoldenIcosian RH.SeedShell
open RH.BilliardBound (HeckeRec HeckeWave)

attribute [-instance] Classical.decEq Classical.propDecidable

local notation "φ" => goldenRatio

/-- **`e^{2πi/a}` is a power of `e^{2πi/K}` exactly when `a ∣ K`.** -/
theorem root_mem_powers_iff {a K : ℕ} (ha : a ≠ 0) (hK : K ≠ 0) :
    (∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / (K : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / (a : ℂ))) ↔ a ∣ K := by
  have hKp := Complex.isPrimitiveRoot_exp K hK
  have hap := Complex.isPrimitiveRoot_exp a ha
  constructor
  · rintro ⟨n, hn⟩
    apply hap.dvd_of_pow_eq_one
    rw [← hn, ← pow_mul, mul_comm n K, pow_mul, hKp.pow_eq_one, one_pow]
  · rintro ⟨j, rfl⟩
    refine ⟨j, ?_⟩
    have hj : (j : ℂ) ≠ 0 := by
      have : j ≠ 0 := by rintro rfl; simp at hK
      exact_mod_cast this
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp

theorem root_pow_div {a K : ℕ} (ha : a ≠ 0) (h : a ∣ K) (hK : K ≠ 0) :
    Complex.exp (2 * ↑π * Complex.I / (K : ℂ)) ^ (K / a) = Complex.exp (2 * ↑π * Complex.I / (a : ℂ)) := by
  obtain ⟨j, rfl⟩ := h
  have hj : (j : ℂ) ≠ 0 := by
    have : j ≠ 0 := by rintro rfl; simp at hK
    exact_mod_cast this
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha), ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- `ω` is the sixth turn: its real part is `cos(2π/6)`. -/
theorem omega6_re : (R φ omega6).re = Real.cos (2 * π / 6) := by
  rw [show 2 * π / 6 = π / 3 by ring, Real.cos_pi_div_three, R_re_vendored]
  simp [cv, omega6]

/-- `ζ` is the fifth turn: its real part is `cos(2π/5)`. -/
theorem zeta5_re : (R φ zeta5).re = Real.cos (2 * π / 5) := (fifth_is_turn zeta5_fifth).2

/-- **The Kuznetsov phase at a twin pair against its Coxeter middle.** The phase bound; `K/6` phase turns make the sixth turn; and either
the middle is the identity and the phase turns reach the Coxeter turn (`K/30` of them) and the fifth turn (`K/5`), or the middle is a
pentagram turn or its reverse and no number of phase turns reaches either. -/
theorem phase_coxeter_middle {p : ℕ} (hp : p.Prime) (hq : (p + 2).Prime) (h7 : 7 ≤ p) :
    (4 * π * ((p + 1 : ℕ) : ℝ) - 2 * π / ((p + 1 : ℕ) : ℝ) - π / ((p + 1 : ℕ) : ℝ) ^ 3 ≤ 4 * π * √(((p + 1 : ℕ) : ℝ) ^ 2 - 1) ∧
      4 * π * √(((p + 1 : ℕ) : ℝ) ^ 2 - 1) ≤ 4 * π * ((p + 1 : ℕ) : ℝ) - 2 * π / ((p + 1 : ℕ) : ℝ)) ∧
    Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ ((p + 1) / 6) = Complex.exp (2 * ↑π * Complex.I / ((6 : ℕ) : ℂ)) ∧
    (((p + 1) % 30 = 0 ∧ IdentityMiddle (p + 1) ∧
        Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ ((p + 1) / 30) = Complex.exp (2 * ↑π * Complex.I / ((30 : ℕ) : ℂ)) ∧
        Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ ((p + 1) / 5) = Complex.exp (2 * ↑π * Complex.I / ((5 : ℕ) : ℂ))) ∨
      (((p + 1) % 30 = 12 ∧ PentagramMiddle (p + 1)) ∨ ((p + 1) % 30 = 18 ∧ ReverseMiddle (p + 1))) ∧
        (¬ ∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / ((30 : ℕ) : ℂ))) ∧
        (¬ ∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / ((5 : ℕ) : ℂ)))) := by
  have hK : p + 1 ≠ 0 := by omega
  have hph := twin_phase (K := ((p + 1 : ℕ) : ℝ)) (by push_cast; norm_cast; omega)
  obtain ⟨h6, -⟩ := twin_middle_turn hp hq h7
  refine ⟨hph, root_pow_div (by norm_num) h6 hK, ?_⟩
  rcases twin_middle_coxeter hp hq h7 with ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩
  · refine Or.inr ⟨Or.inl ⟨h, hm⟩, fun hn => ?_, fun hn => ?_⟩
    · have := (root_mem_powers_iff (by norm_num) hK).1 hn; omega
    · have := (root_mem_powers_iff (by norm_num) hK).1 hn; omega
  · refine Or.inr ⟨Or.inr ⟨h, hm⟩, fun hn => ?_, fun hn => ?_⟩
    · have := (root_mem_powers_iff (by norm_num) hK).1 hn; omega
    · have := (root_mem_powers_iff (by norm_num) hK).1 hn; omega
  · exact Or.inl ⟨h, hm, root_pow_div (by norm_num) (by omega) hK, root_pow_div (by norm_num) (by omega) hK⟩

/-- **On the golden ladder**: a twin rung at `m ≡ 7 (mod 8)` has its phase turns reach the Coxeter turn; at `m ≡ 5 (mod 8)` they reach the
sixth turn and never the Coxeter turn. -/
theorem rung_phase_coxeter {m p : ℕ} (hm : Odd m) (hp : p.Prime) (hq : (p + 2).Prime) (hL : lucas m = p) :
    (m % 8 = 7 ∧ IdentityMiddle (p + 1) ∧
      Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ ((p + 1) / 30) = Complex.exp (2 * ↑π * Complex.I / ((30 : ℕ) : ℂ))) ∨
    (m % 8 = 5 ∧ PentagramMiddle (p + 1) ∧
      Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ ((p + 1) / 6) = Complex.exp (2 * ↑π * Complex.I / ((6 : ℕ) : ℂ)) ∧
      ¬ ∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / ((30 : ℕ) : ℂ))) := by
  have hK : p + 1 ≠ 0 := by omega
  rcases rung_middle_class hm hp hq hL with ⟨h8, h⟩ | ⟨h8, h⟩
  · refine Or.inr ⟨h8, pentagram_middle_of h, root_pow_div (by norm_num) (by omega) hK, fun hn => ?_⟩
    have := (root_mem_powers_iff (by norm_num) hK).1 hn; omega
  · exact Or.inl ⟨h8, identity_middle_of h, root_pow_div (by norm_num) (by omega) hK⟩

/-- **The Coxeter middles in the Kuznetsov phases, in the twin chain.** -/
theorem phase_coxeter_chain {F : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ} (hw : HeckeWave F s lam) :
    (∃ b : ℕ → ℂ, HeckeRec b ∧ (∀ p : ℕ, p.Prime → b p = lam p / (√(p : ℝ) : ℂ)) ∧
      ∀ p : ℕ, p.Prime → (p + 2).Prime → b p * b (p + 2) = b ((p + 1) ^ 2 - 1)) ∧
    -- the two factors of the Coxeter element as turns
    (R φ omega6).re = Real.cos (2 * π / 6) ∧ (R φ zeta5).re = Real.cos (2 * π / 5) ∧
    -- which factor the phase reaches
    (∀ a K : ℕ, a ≠ 0 → K ≠ 0 →
      ((∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / (K : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / (a : ℂ))) ↔ a ∣ K)) ∧
    -- every twin pair past (5, 7): the hexagon always; the pentagon and the Coxeter turn exactly at the identity middle
    (∀ p : ℕ, p.Prime → (p + 2).Prime → 7 ≤ p →
      Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ ((p + 1) / 6) = Complex.exp (2 * ↑π * Complex.I / ((6 : ℕ) : ℂ)) ∧
      ((∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / ((30 : ℕ) : ℂ))) ↔
        IdentityMiddle (p + 1) ∧ (p + 1) % 30 = 0)) ∧
    -- the golden ladder
    (∀ m p : ℕ, Odd m → p.Prime → (p + 2).Prime → lucas m = p →
      (m % 8 = 7 ∧ IdentityMiddle (p + 1) ∧
        Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ ((p + 1) / 30) = Complex.exp (2 * ↑π * Complex.I / ((30 : ℕ) : ℂ))) ∨
      (m % 8 = 5 ∧ PentagramMiddle (p + 1) ∧
        Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ ((p + 1) / 6) = Complex.exp (2 * ↑π * Complex.I / ((6 : ℕ) : ℂ)) ∧
        ¬ ∃ n : ℕ, Complex.exp (2 * ↑π * Complex.I / ((p + 1 : ℕ) : ℂ)) ^ n = Complex.exp (2 * ↑π * Complex.I / ((30 : ℕ) : ℂ)))) ∧
    -- rung 7: the phase is minus one Coxeter turn
    (120 * π - 2 * π / 30 - π / 27000 ≤ 4 * π * √(29 * 31) ∧ 4 * π * √(29 * 31) ≤ 120 * π - 2 * π / 30) := by
  obtain ⟨-, -, hph⟩ := rung_seven_coxeter
  refine ⟨wave_twin_link hw, omega6_re, zeta5_re, fun a K ha hK => root_mem_powers_iff ha hK, fun p hp hq h7 => ?_,
    fun m p hm hp hq hL => rung_phase_coxeter hm hp hq hL, hph⟩
  have hK : p + 1 ≠ 0 := by omega
  obtain ⟨-, hhex, hcase⟩ := phase_coxeter_middle hp hq h7
  refine ⟨hhex, ⟨fun hn => ?_, fun ⟨hm, h⟩ => ⟨(p + 1) / 30, root_pow_div (by norm_num) (by omega) hK⟩⟩⟩
  have h30 := (root_mem_powers_iff (by norm_num) hK).1 hn
  exact ⟨identity_middle_of (by omega), by omega⟩

end RH.TwinLink
