import Vendor.Whole.Dec31.RootTriangle.NodeSymmetry
import Vendor.Whole.Dec24.OggTheorem.OggMonster

/-!
# The primes at 8 are E₈'s cyclotomic structures; the silent primes sit in Ogg's list

Tom, 2026-12-31: "chase this this has to be hinting at somethign deep", "we hav ethe spectral tripple trialitity lots of things".

The condition `p − 1 ∣ n` that picked the primes at 8 and at 24 (`eight`, `twentyfour`) is the condition for a lattice of rank `n` to carry a
fixed-point-free automorphism of order `p`: its characteristic polynomial is then a power of `Φ_p`, of degree `p − 1`, and the lattice is a module over
`ℤ[ζ_p]` of rank `n/(p − 1)`.

* **`e8_cyclotomic`**: for `p = 2, 3, 5`, `C^(30/p)`, a power of E₈'s Coxeter element `C` (`RH.Connect.E8Arithmetic.coxE8`, order `30`), has order
  `p`, and an integer matrix `M` has `M (C^(30/p) − 1) = p · 1`. **`e8_fixes_nothing`**: so `C^(30/p)` fixes no nonzero vector: E₈ is a lattice over
  `ℤ[ζ_p]` of rank `8/(p − 1) = 8, 4, 2`. At `5` the ring holds the golden field, with its two periods `φ⁻¹`, `−φ` (`RH.GoldenDigamma`).
* **`node_thirteen_j`**: at `13` the one node is `j = 5` (Ogg's certificate, `RH.OggTheorem.cert13`).
* **`silent_in_ogg`**: the silent primes are Monster primes, and the one node is fixed by Frobenius (`RH.OggTheorem.ogg`: all nodes fixed exactly at
  the fifteen Monster primes).
* **`turns_table`**: `24/(p − 1) = 24, 12, 6, 4, 2` and `8/(p − 1) = 8, 4, 2`.

**What it teaches.** One number, `k = 24/(p − 1)`, is four things at a silent prime: the number of turns of the one node, the rank of Leech over
`ℤ[ζ_p]`, the exponent of the eta quotient `(η(z)/η(pz))^k` that is the coordinate of `X₀(p)`, and the `k` of the centraliser `p^(1+k)` of the
Monster's class `pB` (Conway and Norton). Here the rank-8 half is proved; the Leech, eta and Monster readings are literature.

**Not here.** Leech's automorphisms of orders `7` and `13` (Leech's automorphism group is not in the tree). That `p − 1 ∣ n` is necessary for a
fixed-point-free automorphism (the characteristic polynomial argument). Connes' spectral triple of the Standard Model: the tree's Connes files are his
Weil-positivity quadratic form, not the triple.
-/

set_option autoImplicit false

noncomputable section

namespace RH.RootTriangle

open Matrix RH.Connect.E8Arithmetic

abbrev cert2 : Matrix (Fin 8) (Fin 8) ℤ := -1

abbrev cert3m : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-2, -1, -1, 1, 0, 0, 1, 0; -1, -3, -1, 1, 0, 1, 0, 1; -1, -2, -3, 1, 1, 0, 1, 1; -2, -3, -2, 0, 1, 1, 1, 1;
    -1, -2, -2, 1, -1, 1, 1, 1; -1, -2, -1, 1, 0, -1, 1, 1; -1, -1, -1, 1, 0, 0, -1, 1; 0, -1, -1, 1, 0, 0, 0, -1]

abbrev cert5m : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-6, -4, 0, 0, 2, 2, 0, 3; -3, -8, -4, 2, 3, 1, 3, 2; -7, -7, -6, 3, 2, 4, 2, 3; -7, -11, -7, 1, 5, 4, 4, 5;
    -7, -9, -4, 2, 1, 4, 3, 4; -5, -6, -4, 2, 2, 0, 3, 3; -3, -5, -2, 1, 2, 1, -1, 3; -3, -2, 0, 0, 1, 1, 0, -1]

/-- **E₈'s cyclotomic structures at `2, 3, 5`.** -/
theorem e8_cyclotomic :
    orderOf (coxE8 ^ 15) = 2 ∧ orderOf (coxE8 ^ 10) = 3 ∧ orderOf (coxE8 ^ 6) = 5 ∧
      cert2 * (coxE8 ^ 15 - 1) = (2 : ℤ) • 1 ∧ cert3m * (coxE8 ^ 10 - 1) = (3 : ℤ) • 1 ∧
      cert5m * (coxE8 ^ 6 - 1) = (5 : ℤ) • 1 := by
  have ho := coxE8_orderOf_vendored
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [orderOf_pow' _ (by norm_num), ho]; rfl
  · rw [orderOf_pow' _ (by norm_num), ho]; rfl
  · rw [orderOf_pow' _ (by norm_num), ho]; rfl

theorem fixes_nothing_of_cert {A M : Matrix (Fin 8) (Fin 8) ℤ} {d : ℤ} (hd : d ≠ 0) (h : M * (A - 1) = d • 1)
    (v : Fin 8 → ℤ) (hv : A *ᵥ v = v) : v = 0 := by
  have h0 : (A - 1) *ᵥ v = 0 := by rw [sub_mulVec, one_mulVec, hv, sub_self]
  have := congrArg (M *ᵥ ·) h0
  simp only [mulVec_mulVec, h, smul_mulVec, one_mulVec, mulVec_zero] at this
  exact (smul_eq_zero.1 this).resolve_left hd

/-- **The turns of order `2, 3, 5` fix no vector of E₈.** -/
theorem e8_fixes_nothing (v : Fin 8 → ℤ) :
    (coxE8 ^ 15 *ᵥ v = v → v = 0) ∧ (coxE8 ^ 10 *ᵥ v = v → v = 0) ∧ (coxE8 ^ 6 *ᵥ v = v → v = 0) :=
  ⟨fixes_nothing_of_cert (by norm_num) e8_cyclotomic.2.2.2.1 v,
    fixes_nothing_of_cert (by norm_num) e8_cyclotomic.2.2.2.2.1 v,
    fixes_nothing_of_cert (by norm_num) e8_cyclotomic.2.2.2.2.2 v⟩

/-- **At `13` the one node is `j = 5`.** -/
theorem node_thirteen_j (K : Type) [Field K] [IsAlgClosed K] [DecidableEq K] [Fact (Nat.Prime 13)] [CharP K 13]
    (x : ↥(ModularCurve.ssPlaces 13 1 K)) : jOf K x = 5 := by
  obtain ⟨j₀, hj₀, h⟩ := RH.OggTheorem.eq_of_mem_ssJSet_of_cert (p := 13) (by norm_num) [5] [9] RH.OggTheorem.cert13 x.2.2.2
  rw [List.mem_singleton] at hj₀
  subst hj₀
  show x.1.evalAt (ModularCurve.jGeomGen K 1) = 5
  rw [h, map_ofNat]

/-- **The silent primes are Monster primes.** -/
theorem silent_in_ogg : ({2, 3, 5, 7, 13} : Finset ℕ) ⊆ RH.Thesis.PackingMass.monsterPrimes := by decide

/-- **One number four ways**: `24/(p − 1)` at the silent primes and `8/(p − 1)` at the primes of E₈. -/
theorem turns_table :
    ([2, 3, 5, 7, 13].map fun p => 24 / (p - 1)) = [24, 12, 6, 4, 2] ∧ ([2, 3, 5].map fun p => 8 / (p - 1)) = [8, 4, 2] ∧
      ∀ p ∈ [2, 3, 5, 7, 13], (p - 1) * (24 / (p - 1)) = 24 := by decide

end RH.RootTriangle
