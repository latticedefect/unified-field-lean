import Vendor.Whole.Dec31.WeilGap.Statements
import Vendor.P2M.Theorems.Thm_Zeta23_thmA0
import Vendor.P2M.Sol.S_Zeta23_thmA1
import Vendor.P2M.Theorems.Thm_Zeta23_Assembly_eventually_N_ge
import Vendor.P2M.Definitions.Def_Zeta23_Statement_SeamClosed

/-!
# Distinct: the distinct ordinates are more than linear in number, unconditionally

The folder's published input `OrdinatesSuperlinear` (`Statements.lean`) is a theorem here, with no hypothesis:

* Zeta23's Theorem A (`Zeta23.thmA0`): at least `(2/3 − ε) N(T, 2T)` of the zeros with `T < γ ≤ 2T` are on the line,
  each counted **once** (`N₀*`);
* Riemann–von Mangoldt (`riemannVonMangoldt_zeta`, through `Zeta23.Assembly.eventually_N_ge`):
  `N(T, 2T) ≥ T log(T/2π) / 4π` for large `T`;
* a point `ρ` of the line is `½ + i Im ρ`, so `Im` is injective on the line and carries `N₀*`'s zeros into
  `Ordinates ∩ (0, 2T]` (`N0star_le_ordinates`).

So `#(Ordinates ∩ (0, 2T]) ≥ T log(T/2π) / 12π`, which beats every `D · 2T`. Theorem A counts each
point on the line once, so no count of simple zeros (Selberg, Levinson, Conrey in print) is needed beyond it.
-/

set_option autoImplicit false

noncomputable section

open Set Filter

namespace RH.WeilGap

/-- The windows of nontrivial zeros are finite (as `RH.ZetaDirac.zerosIn_finite`). -/
theorem zerosIn_finite' (T₁ T₂ : ℝ) : (Zeta23.zerosIn T₁ T₂).Finite :=
  (Zeta23.zetaSeam.finite_window T₁ T₂).subset fun _ hρ => hρ

/-- A point of the line is `½ + i Im ρ`. -/
theorem eq_line_of_re {ρ : ℂ} (h : ρ.re = 1 / 2) : ρ = 1 / 2 + (ρ.im : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [h]

/-- `Im` is injective on the line. -/
theorem im_injOn_line : InjOn Complex.im {ρ : ℂ | ρ.re = 1 / 2} := by
  intro ρ hρ σ hσ h
  rw [eq_line_of_re hρ, eq_line_of_re hσ, h]

/-- `Im` carries the line zeros of a window `(T₁, T₂]`, `T₁ ≥ 0`, into the ordinates in `(0, T₂]`. -/
theorem im_mapsTo {T₁ T₂ : ℝ} (h : 0 ≤ T₁) :
    MapsTo Complex.im (Zeta23.zerosIn T₁ T₂ ∩ {ρ | ρ.re = 1 / 2}) (Ordinates ∩ Ioc 0 T₂) := by
  rintro ρ ⟨⟨hz, h1, h2⟩, hre⟩
  refine ⟨⟨lt_of_le_of_lt h h1, ?_⟩, lt_of_le_of_lt h h1, h2⟩
  rw [← eq_line_of_re hre]
  exact hz.1

/-- Every ordinate in `(0, S]` is the ordinate of a line zero in the window `(0, S]`. -/
theorem ordinates_subset_image (S : ℝ) :
    Ordinates ∩ Ioc 0 S ⊆ Complex.im '' (Zeta23.zerosIn 0 S ∩ {ρ | ρ.re = 1 / 2}) := by
  rintro γ ⟨⟨hγ, hz⟩, -, hS⟩
  refine ⟨1 / 2 + (γ : ℂ) * Complex.I, ⟨⟨⟨hz, ?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩ <;> simp <;> norm_num <;> linarith

/-- The ordinates in `(0, S]` are finitely many. -/
theorem ordinates_finite (S : ℝ) : (Ordinates ∩ Ioc 0 S).Finite :=
  (((zerosIn_finite' 0 S).inter_of_left _).image _).subset (ordinates_subset_image S)

/-- **`N₀*(T, 2T) ≤ #(Ordinates ∩ (0, 2T])`**: Theorem A's points on the line are distinct ordinates. -/
theorem N0star_le_ordinates {T : ℝ} (hT : 0 ≤ T) :
    (Zeta23.N0star T (2 * T) : ℝ) ≤ ((Ordinates ∩ Ioc 0 (2 * T)).ncard : ℝ) := by
  have hinj : InjOn Complex.im (Zeta23.zerosIn T (2 * T) ∩ {ρ | ρ.re = 1 / 2}) :=
    im_injOn_line.mono inter_subset_right
  have h := ncard_le_ncard (image_subset_iff.mpr (im_mapsTo (T₂ := 2 * T) hT)) (ordinates_finite (2 * T))
  rw [hinj.ncard_image] at h
  exact_mod_cast h

/-- **The distinct ordinates are more than linear in number** (`OrdinatesSuperlinear`), with no hypothesis: Theorem A
and Riemann–von Mangoldt give `#(Ordinates ∩ (0, 2T]) ≥ T log(T/2π) / 12π`. -/
theorem ordinatesSuperlinear : OrdinatesSuperlinear := by
  intro D
  obtain ⟨T₁, hT₁⟩ := Zeta23.thmA0 (1 / 3) (by norm_num)
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp
    (Zeta23.Assembly.eventually_N_ge _ P2MW.S_Zeta23_thmA1.Zeta23.riemannVonMangoldt_zeta)
  set T₃ : ℝ := 2 * Real.pi * Real.exp (24 * Real.pi * D) with hT₃
  refine ⟨2 * max (max T₁ T₂) (max T₃ 1), fun S hS => ?_⟩
  set T := S / 2 with hTdef
  have hSe : S = 2 * T := by rw [hTdef]; ring
  have hTm : max (max T₁ T₂) (max T₃ 1) ≤ T := by rw [hTdef]; linarith
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTm
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTm
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTm
  have hTone : 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTm
  have hTpos : 0 < T := by linarith
  have hA := hT₁ T hT1
  have hN := hT₂ T hT2
  rw [P2MW.S_Zeta23_thmA1.Zeta23.zetaZeroConfig_N] at hN
  have hO := N0star_le_ordinates hTpos.le
  have hpi := Real.pi_pos
  -- `log (T/2π) ≥ 24πD`
  have hl : 24 * Real.pi * D ≤ Zeta23.l T := by
    rw [Zeta23.l, ← Real.log_exp (24 * Real.pi * D)]
    apply Real.log_le_log (Real.exp_pos _)
    rw [le_div_iff₀ (by positivity)]
    rw [hT₃] at hT3
    linarith
  have hmain : D * (2 * T) ≤ T * Zeta23.l T / (4 * Real.pi) / 3 := by
    rw [le_div_iff₀ (by norm_num), le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hl hTpos.le]
  rw [hSe]
  have h3 : (2 / 3 - 1 / 3 : ℝ) = 1 / 3 := by norm_num
  rw [h3] at hA
  linarith

end RH.WeilGap

