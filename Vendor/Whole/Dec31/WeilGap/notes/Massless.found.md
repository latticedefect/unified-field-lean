# Massless.lean — found table (before any Lean)

| path:line | name | statement | use |
|---|---|---|---|
| Vendor/Whole/Nov18/GroundStateExists.lean:~95 | `RH.GroundExists.lowerAt_bottom` | `LowerAt x (bottom x)` | `bottom Y_X * ∫ e_X² ≤ weilForm Y_X e_X` |
| Vendor/Whole/Nov17/LocalisedLimit.lean:37 | `RH.Connections.NullWindow.LowerAt` | `∀ g, IsWindow x g → m * ∫ g² ≤ weilForm x g` | unfold the above |
| Vendor/Whole/Dec31/WeilGap/ZeroSide.lean:74 | `RH.WeilGap.bottom_nonneg` | `1 < x → 0 ≤ bottom x` | lower side of squeeze; divide by ∫e_X² |
| Vendor/Whole/Dec31/WeilGap/ZeroSide.lean:82 | `RH.WeilGap.bottom_antitone` | `1 < y → y ≤ x → bottom x ≤ bottom y` | upper side for x ≥ Y_X |
| Vendor/Whole/Nov17/LocalisedLimit.lean:90 | `weilB_self` | `weilB x g g = weilForm x g` | weilForm = weilBInf |
| Vendor/Whole/Nov17/LocalisedLimit.lean:177 | `weilBInf_eq_weilB` | `weilBInf θ h = weilB x θ h` on supports | weilForm = weilBInf (instead of HodgeKernel.weilForm_eq_weilBInf, same proof) |
| Vendor/Whole/Nov17/HodgeCount/FarGhost.lean:224 | `RH.Door1.isWindow_molCut` | `IsWindow (yρ * exp (2(X+1))) (mol ρ (xiCut X))` | e_X is a window at Y_X |
| Vendor/Whole/Nov17/HodgeCount/FarGhost.lean:260 | `RH.Door1.weilBInf_molCut_self_tendsto_zero` | `weilBInf e_X e_X → 0` | W(e_X) → 0 |
| Vendor/Whole/Nov17/HodgeCount/FarGhost.lean:97 | `RH.Door1.poleMoment_xiKernel_ne_zero` | `poleMoment xiKernel ≠ 0` | hypothesis of the above |
| Vendor/Whole/Nov17/HodgeCount/FarGhost.lean:75 | `RH.Door1.exists_window_poleMoment_pos` | ∃ window ρ with M₀ρ > 0 | its proof copied for the normed bump with rOut = 2, keeping `ρ ≥ 0`, `∫ρ = 1`, `supp ρ = ball 0 2` (the existential forgets these) |
| Vendor/Nov01/ConnectWeil.lean | `RH.ConnectWeil.int_pole` | a window times `e^{−v/2}` is integrable | the pole-moment integral of ρ |
| Vendor/Whole/Nov17/CutOverlap.lean:80 | `isWindow_normed` | `IsWindow (exp (2 rOut)) (φ.normed volume)` | ρ is a window |
| Vendor/Whole/Nov17/HodgeCount/FarGhost.lean:118 | `RH.Door1.window_sq_integrable` | `Integrable (g²)` | integral_mono for ∫ e_X² ≥ ∫ indicator |
| Vendor/Whole/Nov17/KernelCut.lean:59 | `xiCut_eq` | `|u| ≤ X → xiCut X u = xiKernel u` | e_X(w) = ∫ρ(v)Φ(w−v) for |w| ≤ 1, X ≥ 3 |
| Vendor/Whole/Nov17/KernelCut.lean:29 | `xiKernel_contDiff` | Φ smooth | Φ continuous, min on [−3,3] |
| Vendor/Whole/Nov21/HodgeKernel/HodgeKernel.lean:395 | `RH.HodgeKernel.xiKernel_pos` | `0 < xiKernel u` | min of Φ on [−3,3] is > 0 |
| Vendor/Whole/Nov17/Mollify.lean:27 | `mol_apply` | `mol ρ f w = ∫ ρ v * f (w − v)` | pointwise lower bound |
| Mathlib | `ContDiffBump.nonneg_normed`, `integral_normed`, `support_normed_eq`, `integrable_normed`, `IsCompact.exists_isMinOn` | | ρ ≥ 0, ∫ρ = 1, support; min of Φ |

Route: (a)-variant. For |w| ≤ 1 and X ≥ 3, e_X(w) = ∫ ρ(v) Φ(w−v) dv ≥ m ∫ρ = m, m = min_{[−3,3]} Φ > 0; so ∫ e_X² ≥ 2m². Then bottom(Y_X) ≤ W(e_X)/(2m²) → 0, and squeeze with nonneg + antitone.

Lemmas I write, with patterns that found nothing:
- `normedBump` facts (ρ ≥ 0 with M₀ρ > 0 as a concrete function): grep `exists_window_nonneg`, `normed.*poleMoment` — only the existential `exists_window_poleMoment_pos`.
- `molCut_ge` (e_X ≥ m on [−1,1]): grep `mol_pos`, `mol_nonneg`, `molCut_pos` — nothing.
- `integral_sq_molCut_ge` (∫ e_X² ≥ 2m²): grep `integral_sq_molCut` — nothing; `integral_sq_le_of_bound` is the upper bound only.
- final squeeze: grep `GroundExists.bottom` + `Tendsto` — only the statement in Gap.lean / Massless.lean.
