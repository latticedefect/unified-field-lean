import Vendor.Whole.Dec29.EichlerSelberg.HeckeOp
import Vendor.Whole.Dec29.EichlerSelberg.IdentityF
import Vendor.Whole.Dec29.EichlerSelberg.IdentityG

/-!
# Property (B): `T̃` exchanges `ker(1 + U + U²)` and `ker(1 + S)`, so `tr(T̃ | W_w) = tr(T̃ | V_w)`

From Popa–Zagier's (16), now pointwise identities (`tt_eq_ttF`, `tt_eq_ttG`):
`T̃ = −F − UFS − U²F + T₁(1 − S)` gives `(1 + S)T̃ = −(1 + S)F(1 + U + U²)` on `V_w`, and
`T̃ = −G − SGU + T₁(1 − U) + (1/12)[⋯](1 − U)` gives `(1 + U + U²)T̃ = −(1 + U + U²)G(1 + S)`, because `S² = U³ = 1`
in even weight. So `T̃` maps `B = ker(1 + U + U²)` into `A = ker(1 + S)` (`maps_B_A`) and `A` into `B` (`maps_A_B`),
and with `A + B = V_w` (`sup_AB`) Popa–Zagier's trace lemma gives **`trace_W_eq_trace_V`** (their Proposition 3).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Polynomial Matrix Mat

theorem S_Si : S * Si = 1 := by ext <;> simp [S, Si]
theorem Si_S : Si * S = 1 := by ext <;> simp [S, Si]
theorem U_Ui : U * Ui = 1 := by ext <;> simp [U, Ui]
theorem Ui_U : Ui * U = 1 := by ext <;> simp [U, Ui]
theorem det_S : S.det = 1 := by simp [S, Mat.det]
theorem det_U : U.det = 1 := by simp [U, Mat.det]

theorem finAt_right {p : ℤ} {ξ : Mat → ℤ} (h : FinAt p ξ) (g gi : Mat) (h1 : g * gi = 1) (h2 : gi * g = 1)
    (hg : gi.det = 1) : FinAt p (fun M => ξ (M * gi)) :=
  finAt_comp h (rightEquiv gi g h2 h1) fun M => by show (M * gi).det = M.det; rw [det_mul, hg, mul_one]

theorem finAt_left {p : ℤ} {ξ : Mat → ℤ} (h : FinAt p ξ) (g gi : Mat) (h1 : g * gi = 1) (h2 : gi * g = 1)
    (hg : gi.det = 1) : FinAt p (fun M => ξ (gi * M)) :=
  finAt_comp h (leftEquiv gi g h2 h1) fun M => by show (gi * M).det = M.det; rw [det_mul, hg, one_mul]

theorem det_Si : Si.det = 1 := by simp [Si, Mat.det]
theorem det_Ui : Ui.det = 1 := by simp [Ui, Mat.det]

/-! ## The five translations of (16) -/

variable (w : ℕ) {p : ℤ} (hp : p ≠ 0)
include hp

theorem hk_rS {ξ : Mat → ℤ} (h : FinAt p ξ) : hk w p (fun M => ξ (rS M)) = actLT w Sc ∘ₗ hk w p ξ := by
  have e : (fun M => ξ (rS M)) = fun M => ξ (M * Si) := by
    funext M; congr 1; ext <;> simp [rS, Si]
  rw [e, hk_right w hp ξ h S Si S_Si Si_S det_S, toC_S]

theorem hk_rU {ξ : Mat → ℤ} (h : FinAt p ξ) : hk w p (fun M => ξ (rU M)) = actLT w Uc ∘ₗ hk w p ξ := by
  have e : (fun M => ξ (rU M)) = fun M => ξ (M * Ui) := by
    funext M; congr 1; ext <;> simp [rU, Ui]
  rw [e, hk_right w hp ξ h U Ui U_Ui Ui_U det_U, toC_U]

theorem hk_lUiS {ξ : Mat → ℤ} (h : FinAt p ξ) :
    hk w p (fun M => ξ (lUiS M)) = actLT w Sc ∘ₗ hk w p ξ ∘ₗ actLT w Uc := by
  have e : (fun M => ξ (lUiS M)) = fun M => (fun N => ξ (N * Si)) (Ui * M) := by
    funext M; congr 1; ext <;> simp [lUiS, Ui, Si] <;> ring
  rw [e, hk_left w hp _ (finAt_right h S Si S_Si Si_S det_Si) U Ui U_Ui Ui_U det_U,
    hk_right w hp ξ h S Si S_Si Si_S det_S, toC_S, toC_U, LinearMap.comp_assoc]

theorem hk_lUU {ξ : Mat → ℤ} (h : FinAt p ξ) :
    hk w p (fun M => ξ (lUU M)) = hk w p ξ ∘ₗ actLT w Uc ∘ₗ actLT w Uc := by
  have e : (fun M => ξ (lUU M)) = fun M => (fun N => ξ (Ui * N)) (Ui * M) := by
    funext M; congr 1; ext <;> simp [lUU, Ui] <;> ring
  rw [e, hk_left w hp _ (finAt_left h U Ui U_Ui Ui_U det_Ui) U Ui U_Ui Ui_U det_U,
    hk_left w hp ξ h U Ui U_Ui Ui_U det_U, toC_U, LinearMap.comp_assoc]

theorem hk_lSrU {ξ : Mat → ℤ} (h : FinAt p ξ) :
    hk w p (fun M => ξ (lSrU M)) = actLT w Uc ∘ₗ hk w p ξ ∘ₗ actLT w Sc := by
  have e : (fun M => ξ (lSrU M)) = fun M => (fun N => ξ (N * Ui)) (Si * M) := by
    funext M; congr 1; ext <;> simp [lSrU, Ui, Si] <;> ring
  rw [e, hk_left w hp _ (finAt_right h U Ui U_Ui Ui_U det_Ui) S Si S_Si Si_S det_S,
    hk_right w hp ξ h U Ui U_Ui Ui_U det_U, toC_S, toC_U, LinearMap.comp_assoc]

omit hp in
theorem finAt_lUiS {ξ : Mat → ℤ} (h : FinAt p ξ) : FinAt p (fun M => ξ (lUiS M)) := by
  have e : (fun M => ξ (lUiS M)) = fun M => (fun N => ξ (N * Si)) (Ui * M) := by
    funext M; congr 1; ext <;> simp [lUiS, Ui, Si] <;> ring
  rw [e]; exact finAt_left (finAt_right h S Si S_Si Si_S det_Si) U Ui U_Ui Ui_U det_Ui

omit hp in
theorem finAt_lUU {ξ : Mat → ℤ} (h : FinAt p ξ) : FinAt p (fun M => ξ (lUU M)) := by
  have e : (fun M => ξ (lUU M)) = fun M => (fun N => ξ (Ui * N)) (Ui * M) := by
    funext M; congr 1; ext <;> simp [lUU, Ui] <;> ring
  rw [e]; exact finAt_left (finAt_left h U Ui U_Ui Ui_U det_Ui) U Ui U_Ui Ui_U det_Ui

omit hp in
theorem finAt_rS {ξ : Mat → ℤ} (h : FinAt p ξ) : FinAt p (fun M => ξ (rS M)) := by
  have e : (fun M => ξ (rS M)) = fun M => ξ (M * Si) := by funext M; congr 1; ext <;> simp [rS, Si]
  rw [e]; exact finAt_right h S Si S_Si Si_S det_Si

omit hp in
theorem finAt_rU {ξ : Mat → ℤ} (h : FinAt p ξ) : FinAt p (fun M => ξ (rU M)) := by
  have e : (fun M => ξ (rU M)) = fun M => ξ (M * Ui) := by funext M; congr 1; ext <;> simp [rU, Ui]
  rw [e]; exact finAt_right h U Ui U_Ui Ui_U det_Ui

omit hp in
theorem finAt_lSrU {ξ : Mat → ℤ} (h : FinAt p ξ) : FinAt p (fun M => ξ (lSrU M)) := by
  have e : (fun M => ξ (lSrU M)) = fun M => (fun N => ξ (N * Ui)) (Si * M) := by
    funext M; congr 1; ext <;> simp [lSrU, Ui, Si] <;> ring
  rw [e]; exact finAt_left (finAt_right h U Ui U_Ui Ui_U det_Ui) S Si S_Si Si_S det_Si

/-! ## (16) on `V_w` -/

/-- **(16), first form, on `V_w`**: `T̃ = −F − (S ∘ F ∘ U) − (F ∘ U ∘ U) + T₁ − S ∘ T₁` (actions, ×24). -/
theorem hk_Tt_F (hp0 : 0 < p) :
    hk w p Tt = -hk w p (sym Fr) - actLT w Sc ∘ₗ hk w p (sym Fr) ∘ₗ actLT w Uc -
      hk w p (sym Fr) ∘ₗ actLT w Uc ∘ₗ actLT w Uc + hk w p (sym T1r) - actLT w Sc ∘ₗ hk w p (sym T1r) := by
  have hF : FinAt p (sym Fr) := finAt_of_boxed (boxed_sym bound_F) hp0
  have hT : FinAt p (sym T1r) := finAt_of_boxed (boxed_sym bound_T1) hp0
  rw [hk_congr w (fun M _ => tt_eq_ttF M)]
  have e : TtF = -(sym Fr) - (fun M => sym Fr (lUiS M)) - (fun M => sym Fr (lUU M)) + sym T1r -
      (fun M => sym T1r (rS M)) := by
    funext M; simp only [TtF, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  have h1 := finAt_neg hF
  have h2 := finAt_sub h1 (finAt_lUiS hF)
  have h3 := finAt_sub h2 (finAt_lUU hF)
  have h4 := finAt_add h3 hT
  rw [e, hk_sub w h4 (finAt_rS hT), hk_add w h3 hT, hk_sub w h2 (finAt_lUU hF), hk_sub w h1 (finAt_lUiS hF),
    hk_neg w hF, hk_lUiS w hp hF, hk_lUU w hp hF, hk_rS w hp hT]

/-- **(16), second form, on `V_w`**: `T̃ = −G − U ∘ G ∘ S + T₁ − U ∘ T₁ + B − U ∘ B` (actions, ×24). -/
theorem hk_Tt_G (hp0 : 0 < p) :
    hk w p Tt = -hk w p (sym Gr) - actLT w Uc ∘ₗ hk w p (sym Gr) ∘ₗ actLT w Sc + hk w p (sym T1r) -
      actLT w Uc ∘ₗ hk w p (sym T1r) + hk w p (sym Br) - actLT w Uc ∘ₗ hk w p (sym Br) := by
  have hG : FinAt p (sym Gr) := finAt_of_boxed (boxed_sym bound_G) hp0
  have hT : FinAt p (sym T1r) := finAt_of_boxed (boxed_sym bound_T1) hp0
  have hB : FinAt p (sym Br) := finAt_of_boxed (boxed_sym bound_B) hp0
  rw [hk_congr w (fun M _ => tt_eq_ttG M)]
  have e : TtG = -(sym Gr) - (fun M => sym Gr (lSrU M)) + sym T1r - (fun M => sym T1r (rU M)) + sym Br -
      (fun M => sym Br (rU M)) := by
    funext M; simp only [TtG, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  have h1 := finAt_neg hG
  have h2 := finAt_sub h1 (finAt_lSrU hG)
  have h3 := finAt_add h2 hT
  have h4 := finAt_sub h3 (finAt_rU hT)
  have h5 := finAt_add h4 hB
  rw [e, hk_sub w h5 (finAt_rU hB), hk_add w h4 hB, hk_sub w h3 (finAt_rU hT), hk_add w h2 hT,
    hk_sub w h1 (finAt_lSrU hG), hk_neg w hG, hk_lSrU w hp hG, hk_rU w hp hT, hk_rU w hp hB]

/-! ## The exchange of `A` and `B`, and the trace -/

/-- **`T̃` maps `ker(1 + U + U²)` into `ker(1 + S)`.** -/
theorem maps_B_A (hw : Even w) (hp0 : 0 < p) (P : degreeLT ℂ (w + 1)) (hP : P ∈ Bsub w) :
    hk w p Tt P ∈ Asub w := by
  rw [Asub, LinearMap.mem_ker, hk_Tt_F w hp hp0]
  rw [Bsub, LinearMap.mem_ker] at hP
  set X := hk w p (sym Fr)
  set Y := hk w p (sym T1r)
  set Sv := actLT w Sc
  set Uv := actLT w Uc
  have hSS : ∀ v, Sv (Sv v) = v := fun v => by
    have := congrArg (fun F => F v) (S_sq w hw); simpa using this
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply] at hP
  have hX : X P + X (Uv P) + X (Uv (Uv P)) = 0 := by rw [← map_add, ← map_add, hP, map_zero]
  have hSX : Sv (X P) + Sv (X (Uv P)) + Sv (X (Uv (Uv P))) = 0 := by rw [← map_add, ← map_add, hX, map_zero]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearMap.id_apply, map_add, map_sub, map_neg, hSS]
  have e : -(X P + Sv (X P)) - (Sv (X (Uv P)) + X (Uv P)) - (X (Uv (Uv P)) + Sv (X (Uv (Uv P)))) +
      (Y P + Sv (Y P)) - (Sv (Y P) + Y P) =
      -(X P + X (Uv P) + X (Uv (Uv P))) - (Sv (X P) + Sv (X (Uv P)) + Sv (X (Uv (Uv P)))) := by abel
  rw [e, hX, hSX, neg_zero, sub_zero]

/-- **`T̃` maps `ker(1 + S)` into `ker(1 + U + U²)`.** -/
theorem maps_A_B (hw : Even w) (hp0 : 0 < p) (P : degreeLT ℂ (w + 1)) (hP : P ∈ Asub w) :
    hk w p Tt P ∈ Bsub w := by
  rw [Bsub, LinearMap.mem_ker, hk_Tt_G w hp hp0]
  rw [Asub, LinearMap.mem_ker] at hP
  set G := hk w p (sym Gr)
  set Y := hk w p (sym T1r)
  set Bv := hk w p (sym Br)
  set Sv := actLT w Sc
  set Uv := actLT w Uc
  have hU3 : ∀ v, Uv (Uv (Uv v)) = v := fun v => by
    have := congrArg (fun F => F v) (U_cube w hw); simpa using this
  simp only [LinearMap.add_apply, LinearMap.id_apply] at hP
  have hG : G P + G (Sv P) = 0 := by rw [← map_add, hP, map_zero]
  have hUG : Uv (G P) + Uv (G (Sv P)) = 0 := by rw [← map_add, hG, map_zero]
  have hUUG : Uv (Uv (G P)) + Uv (Uv (G (Sv P))) = 0 := by rw [← map_add, ← map_add, hG, map_zero, map_zero]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply,
    LinearMap.id_apply, map_add, map_sub, map_neg, hU3]
  have e : -(G P + Uv (G P) + Uv (Uv (G P))) - (Uv (G (Sv P)) + Uv (Uv (G (Sv P))) + G (Sv P)) +
      (Y P + Uv (Y P) + Uv (Uv (Y P))) - (Uv (Y P) + Uv (Uv (Y P)) + Y P) +
      (Bv P + Uv (Bv P) + Uv (Uv (Bv P))) - (Uv (Bv P) + Uv (Uv (Bv P)) + Bv P) =
      -(G P + G (Sv P)) - (Uv (G P) + Uv (G (Sv P))) - (Uv (Uv (G P)) + Uv (Uv (G (Sv P)))) := by abel
  rw [e, hG, hUG, hUUG, neg_zero, sub_zero, sub_zero]

/-- **Popa–Zagier's Proposition 3**: `T̃` preserves `W_w = ker(1 + S) ∩ ker(1 + U + U²)` and
`tr(T̃ | W_w) = tr(T̃ | V_w)`, for even `w ≥ 2` and every `p > 0`. -/
theorem trace_W_eq_trace_V (hw : Even w) (hw0 : w ≠ 0) (hp0 : 0 < p) :
    LinearMap.trace ℂ _ (hk w p Tt) = LinearMap.trace ℂ (Asub w ⊓ Bsub w : Submodule ℂ (degreeLT ℂ (w + 1)))
      ((hk w p Tt).restrict (mapsTo_inf (maps_A_B w hp hw hp0) (maps_B_A w hp hw hp0))) :=
  trace_eq_trace_restrict_inf _ _ (sup_AB w hw hw0) _ (maps_A_B w hp hw hp0) (maps_B_A w hp hw hp0)

end RH.EichlerSelberg
