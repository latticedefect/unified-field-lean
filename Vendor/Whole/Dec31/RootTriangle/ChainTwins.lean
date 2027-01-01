import Vendor.Whole.Dec31.RootTriangle.TrialityPlanes

/-!
# The derivation chain's 6, 12, 7, 13, 11 and its twin primes are the silent levels and the first wave

Tom, 2026-12-31: "anything else in derivation chain clean we should look at", then "Prove it".

`docs/DERIVATION_CHAIN_CLEAN.md` builds on `Z_B = 6` (the plane's coordination), `Z_A = 12` (the kissing number), the "7 blocked modes", `13 = Z_A + 1`,
`143 = 11 · 13 = (Z_A − 1)(Z_A + 1)`, and its Structure 3: the coordination numbers sit between twin primes, `(5, 7)` round `6` and `(11, 13)` round `12`.
On the network at a prime `p` (join 652) those numbers are:

* **`mass_is_zeta`**: the network's mass `(p − 1)/12` is `(1 − p) ζ(−1)`: the chain's `12` is the denominator of `ζ(−1) = −1/12`.
* **`silent_above_five`**: above `5` a level is silent (one node, no wave) exactly when `p = Z_B + 1 = 7` or `p = Z_A + 1 = 13`.
* **`twins_round_six`**: both twins round `Z_B = 6` are silent.
* **`twins_round_twelve`**: round `Z_A = 12` the upper twin `13` is silent and the lower twin `11` carries the first wave, one wave, and it is light modulo
  `5` (`first_wave_is_light_mod_five`).
* **`phase_closure`**: `143 = 11 · 13 = 12² − 1`, the first level with a wave times the last silent one.

**What it teaches.** The chain's coordination numbers enter as the divisors of the mass denominator: a level is silent when `p − 1` divides `12`, and the
primes one above a coordination number, `7` and `13`, are the last two silent levels. The chain's "blocked" `7` and "closing" `13` are light with no wave.

**Not here.** That `12` is the kissing number in this role (it is `−1/ζ(−1)` here; the chain's reading is its own). The twin pair `(137, 139)`: both
networks have `12` nodes and `11` waves, as does `131` (computed).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

namespace RH.RootTriangle

/-- **The mass is `ζ(−1)`**: `(p − 1)/12 = (1 − p) ζ(−1)`. -/
theorem mass_is_zeta (p : ℕ) : ((p : ℂ) - 1) / 12 = (1 - p) * riemannZeta (-1) := by
  rw [RH.ZetaLadder.riemannZeta_neg_odd_values.1]; ring

/-- **Above `5`, silent exactly at `Z_B + 1 = 7` and `Z_A + 1 = 13`.** -/
theorem silent_above_five (p : ℕ) [hp : Fact p.Prime] (h5 : 5 < p) :
    Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2) = 0 ↔ p = 6 + 1 ∨ p = 12 + 1 := by
  have h := (one_node_tfae p (AlgebraicClosure (ZMod p))).out 1 4
  rw [h]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- **Round `Z_B = 6` both twins are silent.** -/
theorem twins_round_six :
    Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 (6 - 1)) 2) = 0 ∧
      Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 (6 + 1)) 2) = 0 := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact ⟨((one_node_tfae 5 (AlgebraicClosure (ZMod 5))).out 1 4).2 (by decide),
    ((one_node_tfae 7 (AlgebraicClosure (ZMod 7))).out 1 4).2 (by decide)⟩

/-- **Round `Z_A = 12` the upper twin is silent and the lower twin carries the first wave, light modulo `5`.** -/
theorem twins_round_twelve :
    Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 (12 + 1)) 2) = 0 ∧
      Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 (12 - 1)) 2) = 1 ∧
      (∀ p : ℕ, p.Prime → Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma0 p) 2) ≠ 0 → 12 - 1 ≤ p) ∧
      ((-2 : ℤ) : ZMod 5) = 3 ∧ eisenNum (12 - 1) = 5 := by
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  exact ⟨((one_node_tfae 13 (AlgebraicClosure (ZMod 13))).out 1 4).2 (by decide), first_wave.2, first_wave.1,
    first_wave_is_light_mod_five.2.2.2.2.2.1, first_wave_is_light_mod_five.2.2.2.2.2.2.1⟩

/-- **`143 = 11 · 13 = 12² − 1`**: the first level with a wave times the last silent level. -/
theorem phase_closure : (12 - 1) * (12 + 1) = 143 ∧ 12 ^ 2 - 1 = 143 ∧ (12 - 1).Prime ∧ (12 + 1).Prime ∧ (6 - 1).Prime ∧
    (6 + 1).Prime := by norm_num

end RH.RootTriangle
