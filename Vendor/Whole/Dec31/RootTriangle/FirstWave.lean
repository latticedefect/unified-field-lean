import Vendor.Whole.Dec31.RootTriangle.OneNode
import Vendor.Whole.Nov17.EisensteinIndex
import Vendor.Nov03.FillM8

/-!
# The first wave is light modulo the golden prime

Tom, 2026-12-31: "chase this hard", after `OneNode.lean`: `11` is both the first prime with a wave and the first where Frobenius fixes `φ`.

Light and the waves of the network at `p` are tied modulo Mazur's number `n(p)`, the numerator of `(p − 1)/12`: on the tree's certified levels
the photon and the cusp lattice span a sublattice of index `n(p)`, and on a cusp vector the step at `2` acts as light's `3` modulo `n(p)`
(`RH.FillM8.BrandtCert.Eisenstein.eisenstein_congruence`, `index_eq_num`, `mazur11`, …).

* **`eisen_num`**: `n(p) = (p − 1)/gcd(p − 1, 12)`. **`silent_iff_eisen_one`**: `n(p) = 1` exactly at `2, 3, 5, 7, 13`: the silent levels are
  the levels with nothing to tie.
* **`five_dvd_eisen_iff`**, **`fifth_turn_iff`**: `5 ∣ n(p)` exactly when `p ≡ 1 mod 5`, exactly when `𝔽_p` holds a fifth turn (a unit of
  order `5`). **`fifth_turn_has_wave`**: so a fifth turn in `𝔽_p` forces a wave.
* **`golden_has_wave`**: where `φ` lies in `𝔽_p` (`x² = x + 1` has a root, `p ≠ 5`), the network has a wave. The silent primes `2, 3, 7, 13`
  are inert in `ℚ(√5)` and `5` ramifies.
* **`first_wave_is_light_mod_five`**: at `11` the step is `B = [[0, 3], [2, 1]]` (the tree's `c11`, Sage's data), every eigenvalue is `3` or
  `−2`, the congruence vector `(3, −3)` is the wave itself with `w B = −2 w`, and `−2 ≡ 3` modulo `5 = n(11)`.
* **`golden_congruence`**: at every certified level with `p ≡ 1 mod 5`, a cusp vector nonzero modulo `5` on which the step acts as `3` modulo `5`;
  at `11, 31, 41, 61, 71, 101` (`golden_levels`).

**What it teaches.** `11` is where the two meet because a fifth turn in `𝔽_p` puts `5` into `n(p)`, and `n(p) > 1` means a wave. At `11`
the one wave differs from light by exactly `5`.

**Not here.** Mazur's theorem at every prime (here: the certified levels up to `293`). The levels `p ≡ 4 mod 5`, where `φ` is in `𝔽_p` but no
fifth turn is: `5 ∤ n(p)` there (`19`: `n = 3`), so the congruence modulo `5` is a property of `ζ₅`, not of `φ`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RootTriangle

open RH.FillM8 RH.FillM8.BrandtCert.Eisenstein Matrix

/-- Mazur's number at `p`: the numerator of `(p − 1)/12`. -/
def eisenNum (p : ℕ) : ℕ := (p - 1) / Nat.gcd (p - 1) 12

/-- **`numerator((p − 1)/12) = (p − 1)/gcd(p − 1, 12)`.** -/
theorem eisen_num {p : ℕ} (hp : 1 ≤ p) : (((p : ℚ) - 1) / 12).num = (eisenNum p : ℤ) := by
  have hg0 : 0 < Nat.gcd (p - 1) 12 := Nat.gcd_pos_of_pos_right _ (by norm_num)
  have ha : (p - 1) / Nat.gcd (p - 1) 12 * Nat.gcd (p - 1) 12 = p - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb : 12 / Nat.gcd (p - 1) 12 * Nat.gcd (p - 1) 12 = 12 := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hb0 : 0 < 12 / Nat.gcd (p - 1) 12 :=
    Nat.div_pos (Nat.le_of_dvd (by norm_num) (Nat.gcd_dvd_right _ _)) hg0
  have hcop := Nat.coprime_div_gcd_div_gcd (m := p - 1) (n := 12) hg0
  unfold eisenNum
  generalize Nat.gcd (p - 1) 12 = g at *
  generalize (p - 1) / g = a at *
  generalize 12 / g = b at *
  have h1 : ((p : ℚ) - 1) = (a : ℚ) * g := by rw [← Nat.cast_mul, ha, Nat.cast_sub hp, Nat.cast_one]
  have h2 : (12 : ℚ) = (b : ℚ) * g := by rw [← Nat.cast_mul, hb]; norm_num
  have e : ((p : ℚ) - 1) / 12 = ((a : ℤ) : ℚ) / ((b : ℤ) : ℚ) := by
    rw [h1, h2, mul_div_mul_right _ _ (by exact_mod_cast hg0.ne')]
    simp
  rw [e, Rat.num_div_eq_of_coprime (by exact_mod_cast hb0) (by simpa using hcop)]

/-- **The silent levels are the levels with nothing to tie**: `n(p) = 1` exactly at `2, 3, 5, 7, 13`. -/
theorem silent_iff_eisen_one {p : ℕ} (hp : p.Prime) : eisenNum p = 1 ↔ p ∈ ({2, 3, 5, 7, 13} : Finset ℕ) := by
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  rw [← (twentyfour.1 p hp)]
  constructor
  · intro h
    have ha : (p - 1) / Nat.gcd (p - 1) 12 * Nat.gcd (p - 1) 12 = p - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    rw [show (p - 1) / Nat.gcd (p - 1) 12 = 1 from h, one_mul] at ha
    rw [← ha]
    exact Nat.gcd_dvd_right _ _
  · intro h
    unfold eisenNum
    rw [Nat.gcd_eq_left h, Nat.div_self hp1]

/-- **`5 ∣ n(p)` exactly when `p ≡ 1 mod 5`.** -/
theorem five_dvd_eisen_iff {p : ℕ} (hp : 1 ≤ p) : 5 ∣ eisenNum p ↔ p % 5 = 1 := by
  have hg : Nat.gcd (p - 1) 12 ∣ 12 := Nat.gcd_dvd_right _ _
  have h5g : ¬ 5 ∣ Nat.gcd (p - 1) 12 := fun h => absurd (h.trans hg) (by norm_num)
  have ha : Nat.gcd (p - 1) 12 * eisenNum p = p - 1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  constructor
  · intro h
    have : 5 ∣ p - 1 := ha ▸ dvd_mul_of_dvd_right h _
    omega
  · intro h
    have h5 : 5 ∣ Nat.gcd (p - 1) 12 * eisenNum p := by rw [ha]; omega
    exact ((Nat.Prime.dvd_mul (by norm_num)).1 h5).resolve_left h5g

/-- **`𝔽_p` holds a fifth turn exactly when `p ≡ 1 mod 5`.** -/
theorem fifth_turn_iff (p : ℕ) [hp : Fact p.Prime] : (∃ ζ : (ZMod p)ˣ, orderOf ζ = 5) ↔ p % 5 = 1 := by
  have hc := ZMod.card_units p
  have h2 := hp.out.two_le
  constructor
  · rintro ⟨ζ, hζ⟩
    have := orderOf_dvd_card (x := ζ)
    rw [hζ, hc] at this
    omega
  · intro h
    haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
    exact exists_prime_orderOf_dvd_card 5 (by rw [hc]; omega)

/-- **A fifth turn in `𝔽_p` forces a wave.** -/
theorem fifth_turn_has_wave (p : ℕ) [hp : Fact p.Prime] (h : ∃ ζ : (ZMod p)ˣ, orderOf ζ = 5) :
    Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2) ≠ 0 := by
  intro h0
  have hs := ((one_node_tfae p (AlgebraicClosure (ZMod p))).out 1 4).1 h0
  have h1 := (silent_iff_eisen_one hp.out).2 hs
  have h5 := (five_dvd_eisen_iff hp.out.one_lt.le).2 ((fifth_turn_iff p).1 h)
  rw [h1] at h5
  norm_num at h5

/-- **`φ` is not in `𝔽_p` at the silent primes `2, 3, 7, 13`**: they are inert in `ℚ(√5)`. -/
theorem silent_inert :
    (∀ y : ZMod 2, y ^ 2 ≠ y + 1) ∧ (∀ y : ZMod 3, y ^ 2 ≠ y + 1) ∧ (∀ y : ZMod 7, y ^ 2 ≠ y + 1) ∧
      (∀ y : ZMod 13, y ^ 2 ≠ y + 1) := by
  decide

/-- **Where `φ` lies in `𝔽_p`, there is a wave** (`p ≠ 5`): the silent primes `2, 3, 7, 13` have no root of `x² = x + 1`. -/
theorem golden_has_wave (p : ℕ) [hp : Fact p.Prime] (h5 : p ≠ 5) (h : ∃ x : ZMod p, x ^ 2 = x + 1) :
    Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2) ≠ 0 := by
  intro h0
  have hs := ((one_node_tfae p (AlgebraicClosure (ZMod p))).out 1 4).1 h0
  obtain ⟨x, hx⟩ := h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · exact silent_inert.1 x hx
  · exact silent_inert.2.1 x hx
  · exact h5 rfl
  · exact silent_inert.2.2.1 x hx
  · exact silent_inert.2.2.2 x hx

/-- The step at `2` at level `11`, as a matrix. -/
abbrev B11 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of c11.B

theorem b11_sq : B11 * B11 - B11 - 6 = 0 := by decide +kernel

/-- **At `11` the first wave is light modulo `5`.** Every eigenvalue of the step is `3` or `−2`; light `(2, 3)` has `3`, the congruence vector
`(3, −3)` has `−2`, and `−2 ≡ 3` modulo `5 = n(11)`, the index of light and the waves. -/
theorem first_wave_is_light_mod_five :
    (∀ (v : Fin 2 → ℤ) (lam : ℤ), v ≠ 0 → v ᵥ* B11 = lam • v → lam = 3 ∨ lam = -2) ∧
      photon c11 = ![2, 3] ∧ hecke c11 (photon c11) = (3 : ℤ) • photon c11 ∧
      congrVec c11 0 = ![3, -3] ∧ hecke c11 (congrVec c11 0) = (-2 : ℤ) • congrVec c11 0 ∧
      ((-2 : ℤ) : ZMod 5) = 3 ∧ eisenNum 11 = 5 ∧ (photonLattice (photon c11)).index = 5 := by
  refine ⟨fun v lam hv h => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide,
    by decide, ?_⟩
  · have h2 : v ᵥ* (B11 * B11) = (lam ^ 2) • v := by
      rw [← Matrix.vecMul_vecMul, h, Matrix.smul_vecMul, h, smul_smul, sq]
    have h0 : v ᵥ* (B11 * B11 - B11 - 6) = 0 := by rw [b11_sq, Matrix.vecMul_zero]
    rw [Matrix.vecMul_sub, Matrix.vecMul_sub, h2, h,
      show (6 : Matrix (Fin 2) (Fin 2) ℤ) = (6 : ℤ) • 1 by decide,
      Matrix.vecMul_smul, Matrix.vecMul_one, ← sub_smul, ← sub_smul] at h0
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra hc; push Not at hc; exact hv (funext hc)
    have := congrFun h0 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    have hq : (lam - 3) * (lam + 2) = 0 := by
      have := (mul_eq_zero.1 this).resolve_right hi
      linear_combination this
    rcases mul_eq_zero.1 hq with h | h
    · left; linarith
    · right; linarith
  · rw [(index_eq_num c11 11 mazur11).1, eisen_num (by norm_num)]
    rfl

/-- **The golden congruence**: at a certified level with `p ≡ 1 mod 5`, the cusp vector `w` is nonzero modulo `5` and `T₂ w − 3 w` is `5` times a
cusp vector: the waves meet light modulo the golden prime. -/
theorem golden_congruence {n q : ℕ} (c : BrandtCert n) (hg : c.Good q) (hm : MazurDeg c q) (hq : 1 ≤ q) (h5 : q % 5 = 1)
    (i₀ : Fin n) :
    congrVec c i₀ ∈ cusp ∧ (¬ ∀ i, (5 : ℤ) ∣ congrVec c i₀ i) ∧
      ∃ u ∈ (cusp : AddSubgroup (Fin n → ℤ)), hecke c (congrVec c i₀) - (3 : ℤ) • congrVec c i₀ = (5 : ℤ) • u := by
  obtain ⟨hw, ⟨u, hu, he⟩, hprim⟩ := eisenstein_congruence c hg i₀
  have hd : deg (photon c) = (eisenNum q : ℤ) := by rw [hm, eisen_num hq]
  obtain ⟨k, hk⟩ := (five_dvd_eisen_iff hq).2 h5
  have h5d : (5 : ℤ) ∣ deg (photon c) := ⟨k, by rw [hd, hk]; push_cast; ring⟩
  refine ⟨hw, fun hall => absurd (hprim 5 h5d hall) (by decide), ?_⟩
  obtain ⟨m, hm'⟩ := h5d
  exact ⟨m • u, AddSubgroup.zsmul_mem _ hu m, by rw [he, hm', mul_smul]⟩

/-- **The golden congruence at the certified levels `11, 31, 41, 61, 71, 101`.** -/
theorem golden_levels :
    (¬ ∀ i, (5 : ℤ) ∣ congrVec c11 0 i) ∧ (¬ ∀ i, (5 : ℤ) ∣ congrVec c31 0 i) ∧ (¬ ∀ i, (5 : ℤ) ∣ congrVec c41 0 i) ∧
      (¬ ∀ i, (5 : ℤ) ∣ congrVec c61 0 i) ∧ (¬ ∀ i, (5 : ℤ) ∣ congrVec c71 0 i) ∧
      (¬ ∀ i, (5 : ℤ) ∣ congrVec c101 0 i) :=
  ⟨(golden_congruence c11 good11_vendored mazur11 (by norm_num) (by norm_num) 0).2.1,
    (golden_congruence c31 good31_vendored mazur31 (by norm_num) (by norm_num) 0).2.1,
    (golden_congruence c41 good41_vendored mazur41 (by norm_num) (by norm_num) 0).2.1,
    (golden_congruence c61 good61_vendored mazur61 (by norm_num) (by norm_num) 0).2.1,
    (golden_congruence c71 good71_vendored mazur71 (by norm_num) (by norm_num) 0).2.1,
    (golden_congruence c101 good101_vendored mazur101 (by norm_num) (by norm_num) 0).2.1⟩

end RH.RootTriangle
