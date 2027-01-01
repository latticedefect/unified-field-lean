import Vendor.Whole.Jan01.GasCharge.Corners
import Vendor.Whole.Dec24.CyclotomicStitch.CyclotomicZeta
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Every cyclotomic field is one neutral gas and `φ(N) − 1` charged gases

Tom, 2027-01-01: "now do every cyclotomic field as gases".

For `Re s > 1` the Dedekind zeta of `ℚ(ζ_N)`, with its finitely many factors at the places over `N` taken off, is
`∏_{χ mod N} L(χ, s)` (`RH.CyclotomicStitch.dedekindZeta_mul_omitDen`), and every continuation of it to `ℂ ∖ {1}` stays so
(`eqOn_continuation`). The principal character is `ζ` with the primes of `N` taken off (Mathlib's
`LFunctionTrivChar_eq_mul_riemannZeta`); every other character is a charged gas (`RH.PrimonGas.charged_gas`).

* **`cyclotomic_gases`**: at every `Re s > ½`, `s ≠ 1`, the neutral gas with its counterterm and the `φ(N) − 1` charged gases,
  `s/(s − 1) · neutral · ∏_{χ ≠ 1} charged_χ`, tend to `ζ(s) ∏_{χ ≠ 1} L(χ, s)`.
* **`all_characters_gases`**: with the primes of `N` put back, they tend to `∏_{χ mod N} L(χ, s)`.
* **`cyclotomic_dedekind_gases`**: so for every continuation `Z` of `ζ_{ℚ(ζ_N)}`, the gases tend to `Z(s) ∏_{v | N}(1 − Nv^{−s})` at
  every `Re s > ½`, `s ≠ 1`; **`cyclotomic_dedekind_far`**: for `Re s > 1` to Mathlib's `ζ_{ℚ(ζ_N)}(s) ∏_{v | N}(1 − Nv^{−s})`.
* **`charged_count`**: there are `φ(N) − 1` charged gases.

**What it teaches.** Every cyclotomic field is the same neutral gas, the primon gas, with one charged gas for each character
that is not principal. Only the neutral gas needs a counterterm; the charged ones need none. `N = 4` and `N = 3` are the mass of
a hole and the colour of a crystal (`hole_mass_gases`, `crystal_gases`), with `φ(N) − 1 = 1`.

**Triviality.** Products of the limits of `neutral_gas` and `charged_gas`; the content is in those and in the tree's cyclotomic
factorisation.

**Not here.** Fields that are not abelian (their `L`-functions are Artin's). The line itself.
-/

set_option autoImplicit false

noncomputable section

open Complex Filter Topology Set

namespace RH.GasCharge

variable {N : ℕ} [NeZero N]

/-- **Every cyclotomic field is one neutral gas and the charged gases of its other characters**: at every `Re s > ½`,
`s ≠ 1`, `s/(s − 1) · neutral · ∏_{χ ≠ 1} charged_χ → ζ(s) ∏_{χ ≠ 1} L(χ, s)`. -/
theorem cyclotomic_gases {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    Tendsto (fun x => s / (s - 1) * neutral x s *
        ∏ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).erase 1, charged χ x s) atTop
      (𝓝 (riemannZeta s * ∏ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).erase 1,
        DirichletCharacter.LFunction χ s)) := by
  have hC : Tendsto (fun x => ∏ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).erase 1, charged χ x s) atTop
      (𝓝 (∏ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).erase 1, DirichletCharacter.LFunction χ s)) :=
    tendsto_finset_prod _ fun χ hχ => charged_tendsto χ (Finset.ne_of_mem_erase hχ) hs
  have h := ((neutral_tendsto hs).const_mul (s / (s - 1))).mul hC
  have hs0 : s ≠ 0 := fun k => by rw [k, Complex.zero_re] at hs; linarith
  have h2 : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have e : s / (s - 1) * (bare s / s) = riemannZeta s := by
    rw [bare_of_ne h1]
    field_simp
  rwa [e] at h

/-- **With the primes of `N` put back, all the characters**: the gases tend to `∏_{χ mod N} L(χ, s)`. -/
theorem all_characters_gases {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    Tendsto (fun x => (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * (s / (s - 1) * neutral x s *
        ∏ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).erase 1, charged χ x s)) atTop
      (𝓝 (∏ χ : DirichletCharacter ℂ N, DirichletCharacter.LFunction χ s)) := by
  have h := (cyclotomic_gases (N := N) hs h1).const_mul (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s)))
  have hT : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s =
      (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
    DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) h1
  have e : (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) *
      (riemannZeta s * ∏ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).erase 1, DirichletCharacter.LFunction χ s) =
      ∏ χ : DirichletCharacter ℂ N, DirichletCharacter.LFunction χ s := by
    rw [← Finset.mul_prod_erase Finset.univ (fun χ => DirichletCharacter.LFunction χ s) (Finset.mem_univ 1), hT]
    ring
  rwa [e] at h

/-- **The Dedekind zeta of `ℚ(ζ_N)`, continued, is these gases**: for every continuation `Z` of `ζ_{ℚ(ζ_N)}` to `ℂ ∖ {1}`, at every
`Re s > ½`, `s ≠ 1`, the gases tend to `Z(s) ∏_{v | N}(1 − Nv^{−s})`. -/
theorem cyclotomic_dedekind_gases (Z : ℂ → ℂ) (hZ : RH.ERHBridge.FC.ERH.IsDedekindZeta (CyclotomicField N ℚ) Z)
    {s : ℂ} (hs : 1 / 2 < s.re) (h1 : s ≠ 1) :
    Tendsto (fun x => (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * (s / (s - 1) * neutral x s *
        ∏ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).erase 1, charged χ x s)) atTop
      (𝓝 (Z s * RH.CyclotomicStitch.omitDen (CyclotomicField N ℚ) N s)) := by
  have e : Z s * RH.CyclotomicStitch.omitDen (CyclotomicField N ℚ) N s =
      ∏ χ : DirichletCharacter ℂ N, DirichletCharacter.LFunction χ s :=
    RH.CyclotomicStitch.eqOn_continuation Z hZ (Set.mem_compl_singleton_iff.2 h1)
  rw [e]
  exact all_characters_gases hs h1

/-- **Far to the right, Mathlib's Dedekind zeta**: for `Re s > 1` the gases tend to `ζ_{ℚ(ζ_N)}(s) ∏_{v | N}(1 − Nv^{−s})`. -/
theorem cyclotomic_dedekind_far {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun x => (∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))) * (s / (s - 1) * neutral x s *
        ∏ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ N)).erase 1, charged χ x s)) atTop
      (𝓝 (NumberField.dedekindZeta (CyclotomicField N ℚ) s * RH.CyclotomicStitch.omitDen (CyclotomicField N ℚ) N s)) := by
  have h1 : s ≠ 1 := fun k => by rw [k, Complex.one_re] at hs; exact lt_irrefl _ hs
  rw [RH.CyclotomicStitch.dedekindZeta_mul_omitDen hs]
  exact all_characters_gases (by linarith) h1

/-- **There are `φ(N) − 1` charged gases.** -/
theorem charged_count : ((Finset.univ : Finset (DirichletCharacter ℂ N)).erase 1).card = N.totient - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ 1), Finset.card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N]

end RH.GasCharge
