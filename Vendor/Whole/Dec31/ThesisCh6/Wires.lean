import Mathlib
import Vendor.Whole.Dec14.AlphaDigits.AlphaDigits
import Vendor.Whole.Dec26.LightCoupling.DressedLight
import Vendor.Whole.Dec26.LightCoupling.OneUnit
import Vendor.Whole.Dec31.ThesisCh5.Wires
import Vendor.Whole.Dec31.ComputableEq.ComputableEq

/-!
# Thesis chapter 6 (September text, α from the 167 network): the wires — the chapter's items stated on the tree's theorems

`dag/plans/2026-12-31_thesis_ch5_ch6_priorities.md` §2. Every item here is already proved in the tree (mostly
`Dec14/AlphaDigits`, `Dec14/GapSurvival`, `Dec26/LightCoupling`); each theorem states the chapter's item and is proved by
the named tree theorem. **α from the 167 network: derived** (`RH.AlphaNetwork.alpha_from_network`, Tom 2026-12-31). Open: which invariant sits at which corner functional (§6.4.2), and the identification with the measured α⁻¹; the table was chosen with the value of 2018 in view, so its agreement with that value is no test. These are theorems about the network's α; the identification with the measured
fine-structure constant is the open prediction.

* **The fixed point and its window** (items 6, 7, 142–144, 154): one fixed point above the photon pole
  (`AlphaDigits.fixed_unique`), in the window `(137.035999083999997850019, …020)` (`alpha_theorem`); the resolvent is
  strictly decreasing in `β` (the naive sum overshoots, `resolvent_strictAnti`) and bounded by `15·3/132` on `β ≥ 135`
  (`abs_resolvent_le`): `fixed_point`, `resolvent_shape`.
* **The resolvent as walks, the log-derivative, the action** (items 53, 54, 72, 160): `Tr[B(βI − B)⁻¹] = Σ σ_k/β^k`
  (`resolvent_hasSum`); the walk count per step is the β-derivative of the log of the gas (`DressedLight.steps_is_mean`);
  the dressed coupling minimises the free energy (`OneUnit.coupling_is_minimum`): `resolvent_walks`, `steps_mean`,
  `action_minimum`.
* **The digit system** (items 70, 73, 77–83, 88, 108, 151): `A·c = rhs` with `c` unique over ℤ, `det A = −768`, the right
  side, δ in closed form, the digit sums, the backbone `137 = σ₁σ₃ + 1 = N_B6 − b`, route two (`AlphaDigits.digits_solve`,
  `digits_unique_int`, `det_cornerA`, `rhs_eq`, `delta_eq`, `delta_pos`, `delta_lt`, `digit_sums`, `backbone`,
  `route_two`): `digit_system`.
* **The cavity** (items 17, 18, 23): `N_B6 = 144 = Z_A²`, `N_B6 − b = 137` (`NB6_eq`, `ZA_sq`, `backbone`): `cavity`.
* **The poles on the critical line** (items 13, 14, 43, 44, 149): the same theorems as chapter 5's gap —
  `ThesisCh5.Wires.cusp_ihara_circle`, `gap_floor`.
-/

namespace RH.ThesisCh6.Wires

open Real Matrix RH.AlphaDigits RH.GapSurvival

/-! ## The fixed point -/

/-- **Items 6, 7, 142: the fixed point, unique above the photon pole, in a window of width `10⁻²¹`.** -/
theorem fixed_point :
    (∀ x y : ℝ, 3 < x → 3 < y → alphaFull x = x → alphaFull y = y → x = y) ∧
    ∃ β : ℝ, 3 < β ∧
      β = ((NB6 - bFrust : ℤ) : ℝ) + (BR * (β • (1 : Matrix (Fin 15) (Fin 15) ℝ) - BR)⁻¹).trace + delta ∧
      (137035999083999997850019 / 10 ^ 21 : ℝ) < β ∧ β < 137035999083999997850020 / 10 ^ 21 := by
  refine ⟨fun x y hx hy hfx hfy => fixed_unique hx hy hfx hfy, ?_⟩
  obtain ⟨β, h3, heq, -, hlo, hhi, -⟩ := alpha_theorem
  exact ⟨β, h3, heq, hlo, hhi⟩

/-- **Items 143, 144: the resolvent falls with `β`, and is small far above the poles.** -/
theorem resolvent_shape :
    (∀ x y : ℝ, 3 < x → x < y → ∑ i, spec167 i / (y - spec167 i) < ∑ i, spec167 i / (x - spec167 i)) ∧
      ∀ β : ℝ, 135 ≤ β → |∑ i, spec167 i / (β - spec167 i)| ≤ 15 * (3 / 132) :=
  ⟨fun _ _ hx hxy => resolvent_strictAnti hx hxy, fun _ hβ => abs_resolvent_le hβ⟩

/-! ## The resolvent, the log-derivative, the action -/

/-- **Item 53: the resolvent counts closed walks**, `Σ_i λ_i/(β − λ_i) = Σ_k σ_k/β^k` for `β > 3`. -/
theorem resolvent_walks {β : ℝ} (hβ : 3 < β) :
    HasSum (fun n : ℕ => (RH.AlphaDigits.sigma (n + 1) : ℝ) / β ^ (n + 1)) (∑ i, spec167 i / (β - spec167 i)) :=
  resolvent_hasSum hβ

/-- **Item 54: the walk count per step is the log-derivative of the gas.** -/
theorem steps_mean {β : ℝ} (hβ : 3 < β) :
    HasDerivAt (fun b => Real.log (RH.DressedLight.gas b)) (-(RH.DressedLight.steps β / β)) β :=
  RH.DressedLight.steps_is_mean hβ

/-- **Items 72, 160: the dressed coupling is the minimum of the free energy.** -/
theorem action_minimum {bare β b : ℝ} (hbare : 15 ≤ bare) (h : RH.DressedLight.Dressed bare β) (hb : 3 < b) (hne : b ≠ β) :
    RH.OneUnit.free bare β < RH.OneUnit.free bare b :=
  RH.OneUnit.coupling_is_minimum hbare h hb hne

/-! ## The digit system and the cavity -/

/-- **Items 70, 73, 77–83, 88, 108, 151: the digit system.** `A·c = rhs`, `c` the only integer solution, `det A = −768`,
`rhs = (32, 122, 243, −625, −145, −147, 28, −125)`, `δ` in closed form with `0 < δ < 1/200`, `Σc = 32`, `Σc² = 24404`, the
parity sums `77`, `−45` with `15 + 77 + 45 = 137`, and the backbone. -/
theorem digit_system :
    cornerA *ᵥ RH.AlphaDigits.digits = rhs ∧ (∀ x : Fin 8 → ℤ, cornerA *ᵥ x = rhs → x = RH.AlphaDigits.digits) ∧ cornerA.det = -768 ∧
      rhs = ![32, 122, 243, -625, -145, -147, 28, -125] ∧
      delta = 22747610304954587 / 5503765708800000000 ∧ 0 < delta ∧ delta < 1 / 200 ∧
      (∑ k, RH.AlphaDigits.digits k = 32 ∧ ∑ k, RH.AlphaDigits.digits k ^ 2 = 24404 ∧ RH.AlphaDigits.digits 1 + RH.AlphaDigits.digits 3 + RH.AlphaDigits.digits 5 + RH.AlphaDigits.digits 7 = 77 ∧
        RH.AlphaDigits.digits 0 + RH.AlphaDigits.digits 2 + RH.AlphaDigits.digits 4 + RH.AlphaDigits.digits 6 = -45 ∧ classH + 77 + 45 = 137) ∧
      RH.AlphaDigits.sigma 1 * RH.AlphaDigits.sigma 3 + 1 = 137 :=
  ⟨digits_solve, digits_unique_int, det_cornerA.1, rhs_eq, delta_eq, delta_pos, delta_lt, digit_sums,
    backbone.2.1⟩

/-- **Items 17, 18, 23: the cavity.** `N_B6 = 144 = Z_A²` and `N_B6 − b = 137`. -/
theorem cavity : NB6 = 144 ∧ ZA ^ 2 = NB6 ∧ NB6 - bFrust = 137 :=
  ⟨NB6_eq, ZA_sq, backbone.1⟩

end RH.ThesisCh6.Wires
