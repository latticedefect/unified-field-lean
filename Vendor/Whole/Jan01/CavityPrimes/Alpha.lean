import Vendor.Whole.Jan01.CavityPrimes.Join
import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits

/-!
# The α backbone's 144 is Eichler's sum of class numbers

`RH.AlphaDigits.NB6 = Tr p₆(B₂(167)) = 144` is the 144 of the α backbone `137 = N_{B₆} − b` (`RH.AlphaDigits.backbone`, used by
`RH.AlphaNetwork.alpha_from_network`). By the tree's Eichler trace formula it is Gross's `Tr B(64)`
(`CavityPrimes.four_levels`), so **`alpha_backbone_eichler`**: the 144 is `(167 − 1)/12 = 83/6` from the two scalar traces plus
`781/6` from the class numbers of the orders of discriminant `−e`, `e ∣ 256 − s²`, in which 167 does not split; and the same
144 comes back at 431 (`cavity_primes`), where the golden factor, and so `b`, is absent.
-/

set_option autoImplicit false

namespace RH.CavityPrimes

open RH.EichlerTrace

attribute [local instance 10000] Int.instDecidableEq instDecidableEqRat

set_option maxRecDepth 100000 in
/-- **The α backbone's 144 is Eichler's sum**, `83/6 + 781/6`, and it recurs at 431. -/
theorem alpha_backbone_eichler :
    (RH.AlphaDigits.NB6 : ℚ) = eichlerSumP 167 64 ∧ RH.AlphaDigits.NB6 - RH.AlphaDigits.bFrust = 137 ∧
      ((167 : ℕ) : ℚ) - 1 = 12 * (83 / 6) ∧
      (L64.map fun we => we.1 * ((1 - (eichlerSym 167 we.2 : ℚ)) / 2)).sum = 781 / 6 ∧
      eichlerSumP 431 64 = 144 := by
  have h167 : eichlerSumP 167 64 = 144 := four_levels.1
  have hsym : ∀ e, eichlerSym 167 e = eichlerNat 167 e := fun e => by
    unfold eichlerSym eichlerNat; rw [eulerSym_eq_eulerNat (by norm_num)]
  refine ⟨by rw [RH.AlphaDigits.NB6_eq, h167]; norm_num, RH.AlphaDigits.backbone.1, by norm_num, ?_,
    (cavity_primes (by norm_num) (by norm_num)).2 (Or.inr rfl)⟩
  simp only [hsym]
  decide +kernel

end RH.CavityPrimes
