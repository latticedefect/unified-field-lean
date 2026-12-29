import Vendor.Whole.Dec29.EichlerSelberg.Orbit
import Vendor.Whole.Dec29.EichlerSelberg.PropB

/-!
# Property (A): `(1 − S) T̃ ≡ T^∞ (1 − S)` modulo `(1 − T)`, at a prime

Popa–Zagier's Theorem A without their Lemma 1. With `ζ = (1 − S) T̃` (coefficients `ζ(M) = T̃(M) − T̃(S⁻¹M)`):
* (16), second form, gives `ζ(M) + ζ(MU⁻¹) + ζ(MU⁻²) = 0` at every matrix (`zeta_U`), since `(1 − S)(1 + S) = 0` and
  `(1 − U)(1 + U + U²) = 0` in even weight;
* (16), first form, gives `ζ(M) + ζ(MS⁻¹) = Y(TM) − Y(M)` (`zeta_S`), since `(1 − S)(1 + U + U²) = (1 − T⁻¹)(1 + U + U²)`
  (`S⁻¹ = U⁻¹T`);
so the orbit sums `a = os ζ` satisfy `a(M) + a(MS) = 0`, `a(M) + a(MU) + a(MU²) = 0`, hence `a(M) = a(MT) + a(MT')`,
and descent kills every orbit with `cd ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Mat

/-! ## Matrix facts -/

theorem Si_mul_Si : Si * Si = -1 := by ext <;> simp [Si]
theorem Ui_cube : Ui * Ui * Ui = -1 := by ext <;> simp [Ui]
theorem Si_eq_Ui_T : Si = Ui * T := by ext <;> simp [Si, Ui, T]
theorem lUiS_eq (M : Mat) : lUiS M = Ui * M * Si := by ext <;> simp [lUiS, Ui, Si] <;> ring
theorem lUU_eq (M : Mat) : lUU M = Ui * (Ui * M) := by ext <;> simp [lUU, Ui] <;> ring
theorem rS_eq (M : Mat) : rS M = M * Si := by ext <;> simp [rS, Si]
theorem lSrU_eq (M : Mat) : lSrU M = Si * M * Ui := by ext <;> simp [lSrU, Si, Ui] <;> ring
theorem rU_eq (M : Mat) : rU M = M * Ui := by ext <;> simp [rU, Ui]

theorem mul_neg_one (M : Mat) : M * (-1) = -M := by ext <;> simp
theorem neg_one_mul (M : Mat) : (-1) * M = -M := by ext <;> simp

/-- `T̃` in the first form of (16), with matrix products. -/
theorem Tt_F (M : Mat) : Tt M = -sym Fr M - sym Fr (Ui * M * Si) - sym Fr (Ui * (Ui * M)) + sym T1r M -
    sym T1r (M * Si) := by
  rw [tt_eq_ttF, TtF, lUiS_eq, lUU_eq, rS_eq]

/-- `T̃` in the second form of (16), with matrix products. -/
theorem Tt_G (M : Mat) : Tt M = -sym Gr M - sym Gr (Si * M * Ui) + sym T1r M - sym T1r (M * Ui) + sym Br M -
    sym Br (M * Ui) := by
  rw [tt_eq_ttG, TtG, lSrU_eq, rU_eq]

/-- `ζ = (1 − S) T̃`: `ζ(M) = T̃(M) − T̃(S⁻¹ M)`. -/
def zeta (M : Mat) : ℤ := Tt M - Tt (Si * M)

theorem zeta_neg (M : Mat) : zeta (-M) = zeta M := by
  rw [zeta, zeta, Tt_neg, mul_neg', Tt_neg]

/-! ## `ζ (1 + U + U²) = 0` -/

/-- `V(N) = G(N) + G(NU⁻¹) + G(NU⁻²)`. -/
def Vfun (N : Mat) : ℤ := sym Gr N + sym Gr (N * Ui) + sym Gr (N * Ui * Ui)

theorem Vfun_neg (N : Mat) : Vfun (-N) = Vfun N := by
  simp only [Vfun, neg_mul', sym_neg]

/-- `Σ_j T̃(M U^{-j}) = −V(M) − V(S⁻¹M)`. -/
theorem Tt_sum_U (M : Mat) : Tt M + Tt (M * Ui) + Tt (M * Ui * Ui) = -Vfun M - Vfun (Si * M) := by
  rw [Tt_G M, Tt_G (M * Ui), Tt_G (M * Ui * Ui)]
  have e1 : M * Ui * Ui * Ui = -M := by rw [mul_assoc' (M * Ui), mul_assoc', ← mul_assoc' Ui, Ui_cube, mul_neg_one]
  have e2 : Si * (M * Ui) * Ui = Si * M * Ui * Ui := by simp only [mul_assoc']
  have e3 : Si * (M * Ui * Ui) * Ui = -(Si * M) := by
    have : Si * (M * Ui * Ui) * Ui = Si * (M * Ui * Ui * Ui) := by simp only [mul_assoc']
    rw [this, e1, mul_neg']
  rw [e1, e2, e3, sym_neg, sym_neg, sym_neg]
  simp only [Vfun]
  ring

/-- **`ζ(M) + ζ(MU⁻¹) + ζ(MU⁻²) = 0`** at every matrix. -/
theorem zeta_U (M : Mat) : zeta M + zeta (M * Ui) + zeta (M * Ui * Ui) = 0 := by
  have h1 := Tt_sum_U M
  have h2 := Tt_sum_U (Si * M)
  have e1 : Si * (M * Ui) = Si * M * Ui := by simp only [mul_assoc']
  have e2 : Si * (M * Ui * Ui) = Si * M * Ui * Ui := by simp only [mul_assoc']
  have e3 : Si * (Si * M) = -M := by rw [← mul_assoc', Si_mul_Si, neg_one_mul]
  rw [e3, Vfun_neg] at h2
  simp only [zeta, e1, e2]
  linarith

/-! ## `ζ (1 + S) ∈ (1 − T⁻¹)R` -/

/-- `G(N) = F(N) + F(NS⁻¹)`. -/
def Gfun (N : Mat) : ℤ := sym Fr N + sym Fr (N * Si)
/-- `Y(M) = G(M) + G(U⁻¹M) + G(U⁻²M)`: the coefficients of `(1 + U + U²) F (1 + S)`. -/
def Yfun (M : Mat) : ℤ := Gfun M + Gfun (Ui * M) + Gfun (Ui * (Ui * M))

theorem Gfun_neg (N : Mat) : Gfun (-N) = Gfun N := by simp only [Gfun, neg_mul', sym_neg]

/-- `T̃(M) + T̃(MS⁻¹) = −Y(M)`: the first form of (16) times `1 + S`. -/
theorem Tt_sum_S (M : Mat) : Tt M + Tt (M * Si) = -Yfun M := by
  rw [Tt_F M, Tt_F (M * Si)]
  have e1 : M * Si * Si = -M := by rw [mul_assoc', Si_mul_Si, mul_neg_one]
  have e2 : Ui * (M * Si) * Si = -(Ui * M) := by
    have : Ui * (M * Si) * Si = Ui * M * (Si * Si) := by simp only [mul_assoc']
    rw [this, Si_mul_Si, mul_neg_one]
  have e3 : Ui * (Ui * (M * Si)) = Ui * (Ui * M) * Si := by simp only [mul_assoc']
  rw [e1, e2, e3, sym_neg, sym_neg]
  simp only [Yfun, Gfun, mul_assoc']
  ring

theorem Yfun_Si (M : Mat) : Yfun (Si * M) = Yfun (T * M) := by
  have e1 : Si * M = Ui * (T * M) := by rw [Si_eq_Ui_T, mul_assoc']
  have e2 : Ui * (Ui * (Ui * (T * M))) = -(T * M) := by
    rw [← mul_assoc', ← mul_assoc', Ui_cube, neg_one_mul]
  simp only [Yfun]
  rw [e1, e2, Gfun_neg]
  ring

/-- **`ζ(M) + ζ(MS⁻¹) = Y(TM) − Y(M)`** at every matrix. -/
theorem zeta_S (M : Mat) : zeta M + zeta (M * Si) = Yfun (T * M) - Yfun M := by
  have h1 := Tt_sum_S M
  have h2 := Tt_sum_S (Si * M)
  have e : Si * (M * Si) = Si * M * Si := by simp only [mul_assoc']
  rw [Yfun_Si] at h2
  simp only [zeta, e]
  linarith

/-! ## The orbit sums of `ζ` -/

theorem Tt_eq_sym : Tt = sym T1r - sym T2r - sym T3r - sym T4r := rfl

theorem bound_Tt {p : ℤ} (hp0 : 0 < p) (M : Mat) (hd : M.det = p) (h : Tt M ≠ 0) : InBox p M := by
  rw [Tt_eq_sym] at h
  simp only [Pi.sub_apply] at h
  by_cases h1 : sym T1r M = 0
  · by_cases h2 : sym T2r M = 0
    · by_cases h3 : sym T3r M = 0
      · exact boxed_sym bound_T4 M p hp0 hd (by intro h4; apply h; rw [h1, h2, h3, h4]; ring)
      · exact boxed_sym bound_T3 M p hp0 hd h3
    · exact boxed_sym bound_T2 M p hp0 hd h2
  · exact boxed_sym bound_T1 M p hp0 hd h1

theorem inBox_Si_mul {n : ℤ} {M : Mat} (h : InBox n (Si * M)) : InBox n M := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [Si] at h1 h2 h3 h4
  exact ⟨by simpa using h3, by simpa using h4, h1, h2⟩

theorem det_Si_mul (M : Mat) : (Si * M).det = M.det := by rw [det_mul, det_Si, one_mul]

theorem bound_zeta {p : ℤ} (hp0 : 0 < p) (M : Mat) (hd : M.det = p) (h : zeta M ≠ 0) : InBox p M := by
  unfold zeta at h
  by_cases h1 : Tt M = 0
  · exact inBox_Si_mul (bound_Tt hp0 (Si * M) (by rw [det_Si_mul, hd]) (by intro h2; apply h; rw [h1, h2]; ring))
  · exact bound_Tt hp0 M hd h1

theorem finAt_zeta {p : ℤ} (hp0 : 0 < p) : FinAt p zeta :=
  (finite_inBox p).subset fun M hM => bound_zeta hp0 M hM.1 hM.2

theorem os_zeta_neg (M : Mat) : os zeta (-M) = os zeta M := by
  rw [← os_negArg]; exact os_congr zeta_neg M

theorem finAt_Yfun {p : ℤ} (hp0 : 0 < p) : FinAt p Yfun := by
  have hF : FinAt p (sym Fr) := finAt_of_boxed (boxed_sym bound_F) hp0
  have hG : FinAt p Gfun := finAt_add hF (finAt_right hF S Si S_Si Si_S det_Si)
  have hG1 : FinAt p (fun M => Gfun (Ui * M)) := finAt_left hG U Ui U_Ui Ui_U det_Ui
  have hG2 : FinAt p (fun M => Gfun (Ui * (Ui * M))) := finAt_left hG1 U Ui U_Ui Ui_U det_Ui
  exact finAt_add (finAt_add hG hG1) hG2

/-- **`a(M) + a(MS⁻¹) = 0`** for the orbit sums `a = os ζ`, at determinant `p`. -/
theorem os_zeta_S {p : ℤ} (hp0 : 0 < p) {M : Mat} (hd : M.det = p) : os zeta M + os zeta (M * Si) = 0 := by
  have hz := finAt_zeta hp0
  have hY := finAt_Yfun hp0
  have hzS : FinAt p (fun N => zeta (N * Si)) := finAt_right hz S Si S_Si Si_S det_Si
  have hYT : FinAt p (fun N => Yfun (T * N)) := by
    have h' := finAt_comp hY shiftEquiv (fun N => det_shiftT 1 N)
    have e : (fun N => Yfun (T * N)) = Yfun ∘ shiftEquiv := by
      funext N; simp only [Function.comp_apply, shiftEquiv, Equiv.coe_fn_mk, T_mul_eq]
    rw [e]; exact h'
  rw [← os_right, ← os_add hp0.ne' hz hzS hd]
  have e : ∀ N, (zeta + fun N => zeta (N * Si)) N = ((fun N => Yfun (T * N)) - Yfun) N := fun N => by
    simp only [Pi.add_apply, Pi.sub_apply]; exact zeta_S N
  rw [os_congr e, os_sub hp0.ne' hYT hY hd]
  have : os (fun N => Yfun (T * N)) M = os Yfun M := by
    unfold os
    simp only [T_mul_eq, shiftT_shiftT]
    exact finsum_comp_equiv (Equiv.addLeft (1 : ℤ)) (f := fun k => Yfun (shiftT k M))
  rw [this, sub_self]

/-- **`a(M) + a(MU⁻¹) + a(MU⁻²) = 0`**, at determinant `p`. -/
theorem os_zeta_U {p : ℤ} (hp0 : 0 < p) {M : Mat} (hd : M.det = p) :
    os zeta M + os zeta (M * Ui) + os zeta (M * Ui * Ui) = 0 := by
  have hz := finAt_zeta hp0
  have hz1 : FinAt p (fun N => zeta (N * Ui)) := finAt_right hz U Ui U_Ui Ui_U det_Ui
  have hz2 : FinAt p (fun N => zeta (N * Ui * Ui)) := by
    have := finAt_right hz1 U Ui U_Ui Ui_U det_Ui
    simpa only using this
  have e0 : os (zeta + (fun N => zeta (N * Ui)) + fun N => zeta (N * Ui * Ui)) M = 0 := by
    have : ∀ N, (zeta + (fun N => zeta (N * Ui)) + fun N => zeta (N * Ui * Ui)) N = 0 := fun N => by
      simp only [Pi.add_apply]; exact zeta_U N
    rw [os_congr this]; unfold os; simp
  rw [os_add hp0.ne' (finAt_add hz hz1) hz2 hd, os_add hp0.ne' hz hz1 hd, os_right,
    show os (fun N => zeta (N * Ui * Ui)) M = os zeta (M * Ui * Ui) by
      unfold os; simp only [shiftT_mul]] at e0
  exact e0

/-! ## The relations on orbits, and descent -/

theorem mul_S_eq (M : Mat) : M * S = -(M * Si) := by ext <;> simp [S, Si]
theorem mul_Ui_eq (M : Mat) : M * Ui = -(M * U * U) := by ext <;> simp [U, Ui] <;> ring
theorem mul_Ui_Ui_eq (M : Mat) : M * Ui * Ui = -(M * U) := by ext <;> simp [U, Ui] <;> ring
theorem mul_T_eq (M : Mat) : M * T = -(M * U * S) := by ext <;> simp [U, S, T] <;> ring
theorem mul_T'_eq (M : Mat) : M * T' = -(M * U * U * S) := by ext <;> simp [U, S, T'] <;> ring
theorem det_mul_one {M g : Mat} (hg : g.det = 1) : (M * g).det = M.det := by rw [det_mul, hg, mul_one]

/-- `a(M) + a(MS) = 0`. -/
theorem osz_S {p : ℤ} (hp0 : 0 < p) {M : Mat} (hd : M.det = p) : os zeta M + os zeta (M * S) = 0 := by
  rw [mul_S_eq, os_zeta_neg]; exact os_zeta_S hp0 hd

/-- `a(M) + a(MU) + a(MU²) = 0`. -/
theorem osz_U {p : ℤ} (hp0 : 0 < p) {M : Mat} (hd : M.det = p) :
    os zeta M + os zeta (M * U) + os zeta (M * U * U) = 0 := by
  have h := os_zeta_U hp0 hd
  rw [mul_Ui_Ui_eq, mul_Ui_eq, os_zeta_neg, os_zeta_neg] at h
  linarith

/-- **`a(M) = a(MT) + a(MT')`.** -/
theorem osz_T {p : ℤ} (hp0 : 0 < p) {M : Mat} (hd : M.det = p) :
    os zeta M = os zeta (M * T) + os zeta (M * T') := by
  have hU : (M * U).det = p := by rw [det_mul_one det_U, hd]
  have hUU : (M * U * U).det = p := by rw [det_mul_one det_U, hU]
  rw [mul_T_eq, mul_T'_eq, os_zeta_neg, os_zeta_neg]
  have h1 := osz_S hp0 hU
  have h2 := osz_S hp0 hUU
  have h3 := osz_U hp0 hd
  linarith

theorem osz_bound {p : ℤ} (hp0 : 0 < p) {M : Mat} (hd : M.det = p) (h : os zeta M ≠ 0) :
    |M.c| ≤ p ∧ |M.d| ≤ p := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, zeta (shiftT k M) ≠ 0 := by
    by_contra hc
    push Not at hc
    apply h
    unfold os
    exact finsum_eq_zero_of_forall_eq_zero hc
  obtain ⟨-, -, h3, h4⟩ := bound_zeta hp0 _ (by rw [det_shiftT, hd]) hk
  exact ⟨by simpa [shiftT] using h3, by simpa [shiftT] using h4⟩

/-- **The orbit sums of `(1 − S) T̃` vanish on every orbit with `cd ≠ 0`.** -/
theorem osz_cd {p : ℤ} (hp0 : 0 < p) {M : Mat} (hd : M.det = p) (hc : M.c ≠ 0) (hdd : M.d ≠ 0) :
    os zeta M = 0 := by
  have hpos := descent (p := p) (os zeta) p (fun N hN h => osz_bound hp0 hN h) (fun N hN => osz_T hp0 hN)
  have hS : (M * S).det = p := by rw [det_mul_one det_S, hd]
  have eS : M * S = ⟨M.b, -M.a, M.d, -M.c⟩ := by ext <;> simp [S]
  rcases lt_or_gt_of_ne hc with hc' | hc' <;> rcases lt_or_gt_of_ne hdd with hd' | hd'
  · rw [← os_zeta_neg]; exact hpos (-M) (by rw [det_neg, hd]) (by simp; omega) (by simp; omega)
  · -- `c < 0 < d`: `MS` has bottom row `(d, −c)`
    have h1 := osz_S hp0 hd
    have : os zeta (M * S) = 0 := hpos _ hS (by rw [eS]; exact hd') (by rw [eS]; simp; omega)
    linarith
  · -- `c > 0 > d`: `−MS` has bottom row `(−d, c)`
    have h1 := osz_S hp0 hd
    have : os zeta (M * S) = 0 := by
      rw [← os_zeta_neg]
      exact hpos _ (by rw [det_neg, hS]) (by rw [eS]; simp; omega) (by rw [eS]; simp; omega)
    linarith
  · exact hpos M hd hc' hd'

/-- On an orbit with `c = 0`, `a(M) = a(MT)`. -/
theorem osz_c0 {p : ℤ} (hp0 : 0 < p) {M : Mat} (hd : M.det = p) (hc : M.c = 0) : os zeta M = os zeta (M * T) := by
  have hT' : (M * T').det = p := by rw [det_mul_one (by simp [T', Mat.det]), hd]
  have hdd : M.d ≠ 0 := by
    intro h0; apply hp0.ne'; rw [← hd, Mat.det, hc, h0]; ring
  rw [osz_T hp0 hd, osz_cd hp0 hT' (by simp [T', hc, hdd]) (by simp [T', hdd]), add_zero]

/-! ## The two upper triangular orbits -/

theorem zeta_eval (M : Mat) : zeta M = Tt M - Tt ⟨M.c, M.d, -M.a, -M.b⟩ := by
  rw [zeta]; congr 2; ext <;> simp [Si]

set_option maxHeartbeats 800000 in
theorem zeta_one (p : ℤ) (hp : 2 ≤ p) (m : ℤ) (hm : m = 0 ∨ p ≤ m ∨ m ≤ -p) :
    zeta ⟨1, m, 0, p⟩ = if m = 0 then 12 else 0 := by
  rw [zeta_eval]
  simp only [Tt, sym, T1r, T2r, T3r, T4r, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

set_option maxHeartbeats 800000 in
theorem zeta_p (p : ℤ) (hp : 2 ≤ p) (k : ℤ) : zeta ⟨p, k, 0, 1⟩ = if k = 0 ∨ k = -1 then 6 else 0 := by
  rw [zeta_eval]
  simp only [Tt, sym, T1r, T2r, T3r, T4r, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

theorem os_zeta_one {p : ℤ} (hp : 2 ≤ p) : os zeta ⟨1, 0, 0, p⟩ = 12 := by
  unfold os
  have e : ∀ k : ℤ, zeta (shiftT k ⟨1, 0, 0, p⟩) = if k = 0 then 12 else 0 := by
    intro k
    have hs : shiftT k ⟨1, 0, 0, p⟩ = ⟨1, k * p, 0, p⟩ := by ext <;> simp [shiftT]
    rw [hs, zeta_one p hp (k * p) (by
      rcases lt_trichotomy k 0 with h | h | h
      · right; right; nlinarith
      · left; simp [h]
      · right; left; nlinarith)]
    by_cases hk : k = 0
    · simp [hk]
    · rw [if_neg (by intro h; rcases mul_eq_zero.1 h with h | h <;> omega), if_neg hk]
  rw [finsum_congr e, finsum_eq_single _ (0 : ℤ) (fun k hk => if_neg hk), if_pos rfl]

theorem os_zeta_p {p : ℤ} (hp : 2 ≤ p) : os zeta ⟨p, 0, 0, 1⟩ = 12 := by
  unfold os
  have e : ∀ k : ℤ, zeta (shiftT k ⟨p, 0, 0, 1⟩) = if k = 0 ∨ k = -1 then 6 else 0 := by
    intro k
    have hs : shiftT k ⟨p, 0, 0, 1⟩ = ⟨p, k, 0, 1⟩ := by ext <;> simp [shiftT]
    rw [hs, zeta_p p hp k]
  rw [finsum_congr e, finsum_eq_sum_of_support_subset (s := {0, -1}) _ (fun k hk => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hk
    rcases hk.1 with h | h <;> simp [h])]
  rw [Finset.sum_pair (by norm_num)]
  norm_num

/-- **`a = 12` on every orbit with `c = 0`** (at a prime `p`). -/
theorem osz_upper {p : ℕ} (hp : p.Prime) {M : Mat} (hd : M.det = p) (hc : M.c = 0) : os zeta M = 12 := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℤ) < p := by omega
  -- reduce to `a > 0`
  wlog ha : 0 < M.a generalizing M
  · have ha0 : M.a ≠ 0 := by intro h0; apply hp0.ne'; rw [← hd, Mat.det, h0, hc]; ring
    rw [← os_zeta_neg]
    exact this (by rw [det_neg, hd]) (by simp [hc]) (by simp; omega)
  obtain ⟨a, b, c, d⟩ := M
  simp only [Mat.det] at hd hc ha
  subst hc
  simp only [mul_zero, sub_zero] at hd
  have hd0 : 0 < d := by
    by_contra h; push Not at h
    have : a * d ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos ha.le h
    omega
  have hdvd : a.toNat ∣ p := by
    refine ⟨d.toNat, ?_⟩
    have : ((a.toNat * d.toNat : ℕ) : ℤ) = a * d := by
      push_cast; rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hd0.le]
    exact_mod_cast (this.trans hd).symm
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h1
  · have ha1 : a = 1 := by have := Int.toNat_of_nonneg ha.le; rw [h1] at this; omega
    subst ha1
    have hdp : d = p := by linarith
    subst hdp
    -- `a(1, b; 0, p) = a(1, 0; 0, p)` by `a(M) = a(MT)`
    have hstep : ∀ b : ℤ, os zeta ⟨1, b, 0, p⟩ = os zeta ⟨1, b + 1, 0, p⟩ := by
      intro b
      rw [osz_c0 hp0 (by simp [Mat.det]) rfl]
      congr 1; ext <;> simp [T]; ring
    have hall : ∀ n : ℕ, os zeta ⟨1, n, 0, p⟩ = 12 ∧ os zeta ⟨1, -(n : ℤ), 0, p⟩ = 12 := by
      intro n
      induction n with
      | zero => simpa using os_zeta_one hp2
      | succ n ih =>
        refine ⟨?_, ?_⟩
        · rw [← ih.1, hstep n]; push_cast; rfl
        · rw [← ih.2, hstep (-((n + 1 : ℕ) : ℤ))]; push_cast; ring_nf
    rcases Int.eq_nat_or_neg b with ⟨n, rfl | rfl⟩
    · exact (hall n).1
    · exact (hall n).2
  · have hap : a = p := by have := Int.toNat_of_nonneg ha.le; rw [h1] at this; omega
    subst hap
    have hd1 : d = 1 := by
      have : (p : ℤ) * d = p * 1 := by linarith
      exact mul_left_cancel₀ hp0.ne' this
    subst hd1
    have hs : (⟨p, b, 0, 1⟩ : Mat) = shiftT b ⟨p, 0, 0, 1⟩ := by ext <;> simp [shiftT]
    rw [hs, os_shift]
    exact os_zeta_p hp2

/-- **`a = −12` on every orbit with `d = 0`.** -/
theorem osz_lower {p : ℕ} (hp : p.Prime) {M : Mat} (hd : M.det = p) (hdd : M.d = 0) : os zeta M = -12 := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have h1 := osz_S hp0 hd
  have h2 := osz_upper hp (M := M * S) (by rw [det_mul_one det_S, hd]) (by simp [S, hdd])
  linarith

end RH.EichlerSelberg
