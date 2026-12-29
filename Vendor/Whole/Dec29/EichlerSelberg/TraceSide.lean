import Vendor.Whole.Dec29.EichlerSelberg.PropB
import Vendor.Whole.Dec29.EichlerSelberg.IdentityE
import Vendor.Whole.Dec29.DeuringCount.PZCore
import Vendor.Whole.Dec29.WeilES.TraceClassSum

/-!
# Property (C): the trace of `T̃` on `V_w` is a class-number sum

`tr(T̃ | V_w) = Σ_M c_M h_w(tr M, p)` (`trace_hk`, from `trace_actLT`). In Popa–Zagier's form (14),
`T̃ = −E + H + (X − SXS) + (Y − U²YU) + (Z − U²ZU)`, the differences of conjugates have trace-weighted sum zero
(`Φ_conj`), `H` is the split hyperbolic class (`Φ_H`: `12(p − 1) h_w(p + 1, p)`), and `E`, the elliptic matrices with
fixed point in `F`, splits as `A + B` (`|z| ≥ 1`, `|z| ≤ 1`), `B` being `A` after `M ↦ (a −c; −b d)`; each counted per trace
is `hurMinus12` (`Φ_A`), so `Σ_{tr = t} E = 2 · hurMinus12 = hurwitz12 = 12 H(4p − t²)`
(`RH.DeuringCount.hurwitz12_eq_two_mul_hurMinus12`).

**`trace_V`**: `tr(T̃ | V_w) = −Σ_t h_w(t, p) H(4p − t²) + (p − 1) h_w(p + 1, p)`, i.e. `−weightedClassSum p w + p^{w+1} − 1`
(times `24`: `12` for the weights, `2` for `±M`).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Polynomial Matrix Mat RH.LefschetzTau

/-! ## The trace functional -/

/-- `Φ(ξ) = Σ_{det M = p} ξ(M) h_w(tr M, p)`. -/
def Φ (w : ℕ) (p : ℤ) (ξ : Mat → ℤ) : ℂ :=
  ∑ᶠ M : Mat, if M.det = p then ((ξ M : ℤ) : ℂ) * (symTrace w M.tr p : ℂ) else 0

theorem support_Φ_subset (w : ℕ) (p : ℤ) (ξ : Mat → ℤ) :
    Function.support (fun M : Mat => if M.det = p then ((ξ M : ℤ) : ℂ) * (symTrace w M.tr p : ℂ) else 0) ⊆
      {M : Mat | M.det = p ∧ ξ M ≠ 0} := by
  intro M hM
  simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hM
  refine ⟨hM.1, fun h => hM.2 ?_⟩
  simp [h]

/-- **The trace of a formal sum on `V_w`**: `tr(Σ ξ(M) (·|M)) = Σ ξ(M) h_w(tr M, p)`. -/
theorem trace_hk (w : ℕ) {p : ℤ} (hp : p ≠ 0) {ξ : Mat → ℤ} (hξ : FinAt p ξ) :
    LinearMap.trace ℂ _ (hk w p ξ) = Φ w p ξ := by
  unfold hk Φ
  rw [map_finsum (LinearMap.trace ℂ _) (hξ.subset (support_hk_subset w p ξ))]
  refine finsum_congr fun M => ?_
  split_ifs with hM
  · rw [map_smul, trace_actLT w (toC M) (det_toC_ne hp hM) M.tr p (by simp [toC, Mat.tr])
      (by rw [det_toC, hM]), smul_eq_mul]
  · simp

theorem Φ_add (w : ℕ) {p : ℤ} {ξ η : Mat → ℤ} (h1 : FinAt p ξ) (h2 : FinAt p η) :
    Φ w p (ξ + η) = Φ w p ξ + Φ w p η := by
  unfold Φ
  rw [← finsum_add_distrib (h1.subset (support_Φ_subset w p ξ)) (h2.subset (support_Φ_subset w p η))]
  refine finsum_congr fun M => ?_
  split_ifs <;> simp [add_mul]

theorem Φ_neg (w : ℕ) {p : ℤ} (ξ : Mat → ℤ) : Φ w p (-ξ) = -Φ w p ξ := by
  unfold Φ
  rw [← finsum_neg_distrib]
  refine finsum_congr fun M => ?_
  split_ifs <;> simp

theorem Φ_sub (w : ℕ) {p : ℤ} {ξ η : Mat → ℤ} (h1 : FinAt p ξ) (h2 : FinAt p η) :
    Φ w p (ξ - η) = Φ w p ξ - Φ w p η := by
  rw [sub_eq_add_neg, Φ_add w h1 (finAt_neg h2), Φ_neg, ← sub_eq_add_neg]

theorem Φ_congr (w : ℕ) {p : ℤ} {ξ η : Mat → ℤ} (h : ∀ M : Mat, M.det = p → ξ M = η M) : Φ w p ξ = Φ w p η := by
  unfold Φ
  refine finsum_congr fun M => ?_
  split_ifs with hM
  · rw [h M hM]
  · rfl

/-- `h_w(−t, n) = (−1)^w h_w(t, n)`. -/
theorem symTrace_neg (t n : ℤ) : ∀ w : ℕ, symTrace w (-t) n = (-1) ^ w * symTrace w t n
  | 0 => by simp [symTrace]
  | 1 => by simp [symTrace]
  | k + 2 => by
    rw [symTrace, symTrace, symTrace_neg t n (k + 1), symTrace_neg t n k]
    ring

/-- Reindexing by an equivalence preserving the determinant and the trace up to sign (even weight). -/
theorem Φ_reindex (w : ℕ) (hw : Even w) (p : ℤ) (ξ : Mat → ℤ) (e : Mat ≃ Mat) (he : ∀ M, (e M).det = M.det)
    (ht : ∀ M, (e M).tr = M.tr ∨ (e M).tr = -M.tr) : Φ w p (fun M => ξ (e M)) = Φ w p ξ := by
  unfold Φ
  conv_rhs => rw [← finsum_comp_equiv e]
  refine finsum_congr fun M => ?_
  simp only [he]
  split_ifs
  · rcases ht M with h | h
    · rw [h]
    · rw [h, symTrace_neg, hw.neg_one_pow, one_mul]
  · rfl

theorem tr_neg' (M : Mat) : (-M).tr = -M.tr := tr_neg M

theorem Φ_sym (w : ℕ) (hw : Even w) {p : ℤ} {f : Mat → ℤ} (hf : FinAt p f) : Φ w p (sym f) = 2 * Φ w p f := by
  have hf' : FinAt p (fun M => f (-M)) := finAt_comp hf (Equiv.neg Mat) (fun M => det_neg M)
  have : sym f = f + fun M => f (-M) := rfl
  have h2 := Φ_reindex w hw p f (Equiv.neg Mat) (fun M => det_neg M) (fun M => Or.inr (tr_neg M))
  simp only [Equiv.neg_apply] at h2
  rw [this, Φ_add w hf hf', h2, two_mul]

/-! ## The differences of conjugates in (14) do not contribute -/

/-- `S⁻¹ M S = (d −c; −b a)`; `cS M = −conjS M`. -/
def conjS (M : Mat) : Mat := ⟨M.d, -M.c, -M.b, M.a⟩
/-- `U M U⁻¹ = (d − b, a − c + b − d; −b, a + b)`; `cU M = −conjU M`. -/
def conjU (M : Mat) : Mat := ⟨M.d - M.b, M.a - M.c + M.b - M.d, -M.b, M.a + M.b⟩
/-- `U⁻¹ N U`. -/
def conjUi (N : Mat) : Mat := ⟨N.c + N.d, -N.c, N.c - N.a + N.d - N.b, N.a - N.c⟩

def conjSEquiv : Mat ≃ Mat where
  toFun := conjS
  invFun := conjS
  left_inv M := by ext <;> simp [conjS]
  right_inv M := by ext <;> simp [conjS]

def conjUEquiv : Mat ≃ Mat where
  toFun := conjU
  invFun := conjUi
  left_inv M := by ext <;> simp [conjU, conjUi] <;> ring
  right_inv M := by ext <;> simp [conjU, conjUi] <;> ring

def cSEquiv : Mat ≃ Mat where
  toFun := cS
  invFun := cS
  left_inv M := by ext <;> simp [cS]
  right_inv M := by ext <;> simp [cS]

def cUEquiv : Mat ≃ Mat where
  toFun := cU
  invFun := fun N => -conjUi N
  left_inv M := by ext <;> simp [cU, conjUi] <;> ring
  right_inv M := by ext <;> simp [cU, conjUi] <;> ring

theorem det_conjS (M : Mat) : (conjS M).det = M.det := by simp only [conjS, Mat.det]; ring
theorem det_conjU (M : Mat) : (conjU M).det = M.det := by simp only [conjU, Mat.det]; ring
theorem tr_conjS (M : Mat) : (conjS M).tr = M.tr := by simp only [conjS, Mat.tr]; ring
theorem tr_conjU (M : Mat) : (conjU M).tr = M.tr := by simp only [conjU, Mat.tr]; ring
theorem det_cS (M : Mat) : (cS M).det = M.det := by simp only [cS, Mat.det]; ring
theorem det_cU (M : Mat) : (cU M).det = M.det := by simp only [cU, Mat.det]; ring
theorem cS_eq (M : Mat) : cS M = -conjS M := by ext <;> simp [cS, conjS]
theorem cU_eq (M : Mat) : cU M = -conjU M := by ext <;> simp [cU, conjU] <;> ring

theorem Φ_conjS (w : ℕ) (hw : Even w) (p : ℤ) (f : Mat → ℤ) : Φ w p (fun M => sym f (cS M)) = Φ w p (sym f) := by
  have e : (fun M => sym f (cS M)) = fun M => sym f (conjSEquiv M) := by
    funext M; rw [cS_eq, sym_neg]; rfl
  rw [e, Φ_reindex w hw p _ conjSEquiv det_conjS (fun M => Or.inl (tr_conjS M))]

theorem Φ_conjU (w : ℕ) (hw : Even w) (p : ℤ) (f : Mat → ℤ) : Φ w p (fun M => sym f (cU M)) = Φ w p (sym f) := by
  have e : (fun M => sym f (cU M)) = fun M => sym f (conjUEquiv M) := by
    funext M; rw [cU_eq, sym_neg]; rfl
  rw [e, Φ_reindex w hw p _ conjUEquiv det_conjU (fun M => Or.inl (tr_conjU M))]

/-- **The trace functional of `T̃` is that of `−E + H`**: the conjugate differences cancel. -/
theorem Φ_Tt (w : ℕ) (hw : Even w) {p : ℤ} (hp0 : 0 < p) : Φ w p Tt = -Φ w p (sym Er) + Φ w p (sym Hr) := by
  have hE : FinAt p (sym Er) := finAt_of_boxed (boxed_sym bound_E) hp0
  have hH : FinAt p (sym Hr) := finAt_of_boxed (boxed_sym bound_H) hp0
  have hX : FinAt p (sym Xr) := finAt_of_boxed (boxed_sym bound_X) hp0
  have hY : FinAt p (sym Yr) := finAt_of_boxed (boxed_sym bound_Y) hp0
  have hZ : FinAt p (sym Zr) := finAt_of_boxed (boxed_sym bound_Z) hp0
  have hXc : FinAt p (fun M => sym Xr (cS M)) := finAt_comp hX cSEquiv det_cS
  have hYc : FinAt p (fun M => sym Yr (cU M)) := finAt_comp hY cUEquiv det_cU
  have hZc : FinAt p (fun M => sym Zr (cU M)) := finAt_comp hZ cUEquiv det_cU
  rw [Φ_congr w (fun M _ => tt_eq_ttE M)]
  have e : TtE = -(sym Er) + sym Hr + sym Xr - (fun M => sym Xr (cS M)) + sym Yr - (fun M => sym Yr (cU M)) +
      sym Zr - (fun M => sym Zr (cU M)) := by
    funext M; simp only [TtE, Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  have h1 := finAt_neg hE
  have h2 := finAt_add h1 hH
  have h3 := finAt_add h2 hX
  have h4 := finAt_sub h3 hXc
  have h5 := finAt_add h4 hY
  have h6 := finAt_sub h5 hYc
  have h7 := finAt_add h6 hZ
  rw [e, Φ_sub w h7 hZc, Φ_add w h6 hZ, Φ_sub w h5 hYc, Φ_add w h4 hY, Φ_sub w h3 hXc, Φ_add w h2 hX,
    Φ_add w h1 hH, Φ_neg, Φ_conjS w hw, Φ_conjU w hw, Φ_conjU w hw]
  ring

/-! ## `E = A + B`, and `B` is `A` transposed -/

/-- `A = ⟨0 ≤ a − d ≤ c ≤ −b; 0 < c⟩`: the matrices with fixed point in `F⁺` (`|z| ≥ 1`). -/
def Ar (M : Mat) : ℤ :=
  if 0 < M.c then if 0 ≤ M.a - M.d then if M.a - M.d ≤ M.c then if M.c ≤ -M.b then
    wChain (M.a - M.d) M.c (-M.b) else 0 else 0 else 0 else 0

/-- `B = ⟨0 ≤ a − d ≤ −b ≤ c; b < 0⟩`: the matrices with fixed point in `F⁻` (`|z| ≤ 1`). -/
def Brr (M : Mat) : ℤ :=
  if 0 ≤ M.c then if M.b < 0 then if 0 ≤ M.a - M.d then if M.a - M.d ≤ -M.b then if -M.b ≤ M.c then
    wChain (M.a - M.d) (-M.b) M.c else 0 else 0 else 0 else 0 else 0

theorem Ar_eq (M : Mat) : A1r M + T3r M = Ar M := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [A1r, T3r, Ar, wChain]
  omega

theorem Brr_eq (M : Mat) : B1r M + T4r M = Brr M := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [B1r, T4r, Brr, wChain]
  omega

/-- `M ↦ (a −c; −b d)`, an involution preserving determinant and trace. -/
def tauM (M : Mat) : Mat := ⟨M.a, -M.c, -M.b, M.d⟩

def tauEquiv : Mat ≃ Mat where
  toFun := tauM
  invFun := tauM
  left_inv M := by ext <;> simp [tauM]
  right_inv M := by ext <;> simp [tauM]

theorem Brr_eq_Ar_tau (M : Mat) : Brr M = Ar (tauM M) := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [Brr, Ar, tauM, wChain, neg_neg]
  split_ifs <;> omega

theorem sym_Er_eq (M : Mat) : sym Er M = sym Ar M + sym Brr M := by
  rw [E_split]
  simp only [sym]
  rw [← Ar_eq, ← Ar_eq, ← Brr_eq, ← Brr_eq]
  ring

theorem bound_Ar : Boxed Ar := by box_tac Ar
theorem bound_Brr : Boxed Brr := by box_tac Brr

theorem Φ_Er (w : ℕ) (hw : Even w) {p : ℤ} (hp0 : 0 < p) : Φ w p (sym Er) = 4 * Φ w p Ar := by
  have hA : FinAt p Ar := finAt_of_boxed bound_Ar hp0
  have hB : FinAt p Brr := finAt_of_boxed bound_Brr hp0
  have e : sym Er = sym Ar + sym Brr := funext sym_Er_eq
  have hB' : Φ w p Brr = Φ w p Ar := by
    have : Brr = fun M => Ar (tauEquiv M) := funext Brr_eq_Ar_tau
    rw [this, Φ_reindex w hw p Ar tauEquiv (fun M => by simp only [tauEquiv, Equiv.coe_fn_mk, tauM, Mat.det]; ring)
      (fun M => Or.inl (by simp only [tauEquiv, Equiv.coe_fn_mk, tauM, Mat.tr]))]
  rw [e, Φ_add w (finAt_of_boxed (boxed_sym bound_Ar) hp0) (finAt_of_boxed (boxed_sym bound_Brr) hp0),
    Φ_sym w hw hA, Φ_sym w hw hB, hB']
  ring

/-! ## `A` counted by trace is `hurMinus12` -/

/-- The box of radius `n`, as a `Finset`. -/
def boxF (n : ℤ) : Finset Mat :=
  ((Finset.Icc (-n) n) ×ˢ (Finset.Icc (-n) n) ×ˢ (Finset.Icc (-n) n) ×ˢ (Finset.Icc (-n) n)).image
    (fun x => (⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ : Mat))

theorem mem_boxF {n : ℤ} {M : Mat} (h : InBox n M) : M ∈ boxF n := by
  obtain ⟨a, b, c, d⟩ := M
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [boxF, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
  exact ⟨(a, b, c, d), ⟨abs_le.1 h1, abs_le.1 h2, abs_le.1 h3, abs_le.1 h4⟩, rfl⟩

theorem chi_eq_wChain (a b c : ℤ) (ha : 1 ≤ a) : ((RH.DeuringCount.chiMinus12 a b c : ℕ) : ℤ) = wChain b a c := by
  unfold RH.DeuringCount.chiMinus12 wChain
  split_ifs <;> omega

/-- The value of `A` at a matrix of determinant `p`, as the `minusTerm` of its triple. -/
theorem Ar_eq_minusTerm {p : ℕ} {M : Mat} (hd : M.det = p) (hA : Ar M ≠ 0) :
    ((M.tr) ^ 2 < 4 * p) ∧ 1 ≤ M.c ∧ 0 ≤ M.a - M.d ∧ M.a - M.d ≤ M.c ∧ M.c ≤ -M.b ∧
      ((4 * (p : ℤ) - M.tr ^ 2).toNat : ℤ) = 4 * M.c * (-M.b) - (M.a - M.d) ^ 2 ∧
      Ar M = ((RH.DeuringCount.minusTerm (4 * p - M.tr ^ 2).toNat M.c.toNat ((M.a - M.d).toNat : ℤ) : ℕ) : ℤ) := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [Mat.det, Mat.tr] at hd ⊢
  have hA' := hA
  simp only [Ar] at hA'
  split_ifs at hA' with h1 h2 h3 h4 <;> try exact absurd rfl hA'
  have ht : (a + d) ^ 2 = (a - d) ^ 2 + 4 * p - 4 * c * (-b) := by rw [← hd]; ring
  have hcc : c * c ≤ c * (-b) := mul_le_mul_of_nonneg_left h4 (by omega)
  have hBB : (a - d) * (a - d) ≤ c * c := mul_le_mul h3 h3 h2 (by omega)
  have ht4 : (a + d) ^ 2 < 4 * p := by nlinarith
  have hD : ((4 * (p : ℤ) - (a + d) ^ 2).toNat : ℤ) = 4 * c * (-b) - (a - d) ^ 2 := by
    rw [Int.toNat_of_nonneg (by omega)]; linarith
  refine ⟨ht4, h1, h2, h3, h4, hD, ?_⟩
  have hc' : ((c.toNat : ℕ) : ℤ) = c := Int.toNat_of_nonneg (by omega)
  have hB' : (((a - d).toNat : ℕ) : ℤ) = a - d := Int.toNat_of_nonneg h2
  have h4c : (4 : ℤ) * (c.toNat : ℕ) ≠ 0 := by rw [hc']; omega
  have hq : ((((a - d).toNat : ℕ) : ℤ)) ^ 2 + ((4 * (p : ℤ) - (a + d) ^ 2).toNat : ℤ) = 4 * ((c.toNat : ℕ) : ℤ) * (-b) := by
    rw [hB', hc', hD]; ring
  have hqd : (((((a - d).toNat : ℕ) : ℤ)) ^ 2 + ((4 * (p : ℤ) - (a + d) ^ 2).toNat : ℤ)) / (4 * ((c.toNat : ℕ) : ℤ)) = -b := by
    rw [hq, Int.mul_ediv_cancel_left _ h4c]
  unfold RH.DeuringCount.minusTerm
  rw [if_pos ⟨⟨-b, hq⟩, by rw [hqd, hc']; exact h4⟩, hqd, chi_eq_wChain _ _ _ (by rw [hc']; exact h1), hc', hB',
    Ar, if_pos h1, if_pos h2, if_pos h3, if_pos h4]

/-- The triple of a matrix: trace, `c`, `a − d`. -/
def triM (M : Mat) : Σ _ : ℤ, Σ _ : ℕ, ℕ := ⟨M.tr, M.c.toNat, (M.a - M.d).toNat⟩

/-- **`A` counted with the weight `h_w(tr M, p)` is the class-number sum over `F⁺`**:
`Σ_{det M = p} A(M) h_w(tr M, p) = Σ_{t² < 4p} h_w(t, p) Σ_{(a, b, c) ∈ F⁺} χ⁻(a, b, c)`. -/
theorem Φ_Ar (w : ℕ) (p : ℕ) (hp : 0 < p) :
    Φ w p Ar = ∑ x ∈ RH.DeuringCount.idx p, (symTrace w x.1 p : ℂ) *
      ((RH.DeuringCount.minusTerm (4 * p - x.1 ^ 2).toNat x.2.1 (x.2.2 : ℤ) : ℕ) : ℂ) := by
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  unfold Φ
  rw [finsum_eq_sum_of_support_subset _ (s := boxF p) (fun M hM => by
    have := support_Φ_subset w p Ar hM
    exact mem_boxF (bound_Ar M p hp' this.1 this.2))]
  have hnz : ∀ M : Mat, (if M.det = (p : ℤ) then ((Ar M : ℤ) : ℂ) * (symTrace w M.tr p : ℂ) else 0) ≠ 0 →
      M.det = p ∧ Ar M ≠ 0 := by
    intro M hM
    by_cases hd : M.det = p
    · refine ⟨hd, fun h => hM ?_⟩; rw [if_pos hd, h]; simp
    · exact absurd (if_neg hd) hM
  refine Finset.sum_bij_ne_zero (fun M _ _ => triM M) ?_ ?_ ?_ ?_
  · -- the triple lies in the index set
    intro M _ hM
    obtain ⟨hd, hA⟩ := hnz M hM
    obtain ⟨ht4, h1, h2, h3, g4, hD, -⟩ := Ar_eq_minusTerm hd hA
    simp only [triM, RH.DeuringCount.idx, Finset.mem_sigma, List.mem_toFinset, RH.WeilES.mem_hasseRange,
      Finset.mem_Icc, Finset.mem_range]
    refine ⟨ht4, ⟨by omega, ?_⟩, by omega⟩
    rw [Nat.le_sqrt]
    have hc' : ((M.c.toNat : ℕ) : ℤ) = M.c := Int.toNat_of_nonneg (by omega)
    have hcc : M.c * M.c ≤ M.c * (-M.b) := mul_le_mul_of_nonneg_left g4 (by omega)
    have hBB : (M.a - M.d) * (M.a - M.d) ≤ M.c * M.c := mul_le_mul h3 h3 h2 (by omega)
    have : ((M.c.toNat * M.c.toNat : ℕ) : ℤ) ≤ ((4 * (p : ℤ) - M.tr ^ 2).toNat : ℤ) := by
      push_cast; rw [hc', hD]; nlinarith
    exact_mod_cast this
  · -- injective on the support
    intro M₁ _ hM₁ M₂ _ hM₂ h
    obtain ⟨hd₁, hA₁⟩ := hnz M₁ hM₁
    obtain ⟨hd₂, hA₂⟩ := hnz M₂ hM₂
    obtain ⟨-, c1, e1, -, -, -, -⟩ := Ar_eq_minusTerm hd₁ hA₁
    obtain ⟨-, c2, e2, -, -, -, -⟩ := Ar_eq_minusTerm hd₂ hA₂
    obtain ⟨a₁, b₁, c₁, d₁⟩ := M₁
    obtain ⟨a₂, b₂, c₂, d₂⟩ := M₂
    simp only [triM, Mat.tr, Sigma.mk.injEq, heq_eq_eq] at h
    simp only [Mat.det] at hd₁ hd₂ c1 c2 e1 e2
    obtain ⟨ht, hc, hB⟩ := h
    have hc' : c₁ = c₂ := by omega
    have hB' : a₁ - d₁ = a₂ - d₂ := by omega
    subst hc'
    have ha : a₁ = a₂ := by omega
    have hd : d₁ = d₂ := by omega
    subst ha; subst hd
    have hb : b₁ = b₂ := by
      have : b₁ * c₁ = b₂ * c₁ := by linarith
      exact mul_right_cancel₀ (by omega) this
    subst hb; rfl
  · -- surjective onto the nonzero terms
    intro x hx hg
    obtain ⟨t, a, j⟩ := x
    simp only [RH.DeuringCount.idx, Finset.mem_sigma, List.mem_toFinset, RH.WeilES.mem_hasseRange,
      Finset.mem_Icc, Finset.mem_range] at hx
    obtain ⟨ht4, ⟨ha1, haD⟩, hja⟩ := hx
    have hmt : RH.DeuringCount.minusTerm (4 * p - t ^ 2).toNat a (j : ℤ) ≠ 0 := by
      intro h; apply hg; simp [h]
    have hh : (symTrace w t p : ℂ) ≠ 0 := by intro h; apply hg; simp [h]
    unfold RH.DeuringCount.minusTerm at hmt
    split_ifs at hmt with hdiv
    · obtain ⟨⟨q, hq⟩, haC⟩ := hdiv
      have ha1' : (1 : ℤ) ≤ a := by exact_mod_cast ha1
      have hja' : (j : ℤ) ≤ a := by omega
      have hD : ((4 * (p : ℤ) - t ^ 2).toNat : ℤ) = 4 * p - t ^ 2 := Int.toNat_of_nonneg (by omega)
      have hCq : ((j : ℤ) ^ 2 + ((4 * (p : ℤ) - t ^ 2).toNat : ℤ)) / (4 * a) = q := by
        rw [hq, Int.mul_ediv_cancel_left _ (by omega : (4 : ℤ) * a ≠ 0)]
      rw [hCq] at haC
      rw [hD] at hq
      have h4 : ((j : ℤ) ^ 2 - t ^ 2) % 4 = 0 := by
        have : (j : ℤ) ^ 2 - t ^ 2 = 4 * (a * q - p) := by linear_combination hq
        rw [this]; exact Int.mul_emod_right _ _
      have hpar : (t - j) % 2 = 0 := by
        rcases Int.emod_two_eq_zero_or_one t with h | h <;> rcases Int.emod_two_eq_zero_or_one (j : ℤ) with h' | h'
        · omega
        · exfalso
          obtain ⟨u, hu⟩ : ∃ u, t = 2 * u := ⟨t / 2, by omega⟩
          obtain ⟨v, hv⟩ : ∃ v, (j : ℤ) = 2 * v + 1 := ⟨(j : ℤ) / 2, by omega⟩
          rw [hu, hv] at h4; ring_nf at h4; omega
        · exfalso
          obtain ⟨u, hu⟩ : ∃ u, t = 2 * u + 1 := ⟨t / 2, by omega⟩
          obtain ⟨v, hv⟩ : ∃ v, (j : ℤ) = 2 * v := ⟨(j : ℤ) / 2, by omega⟩
          rw [hu, hv] at h4; ring_nf at h4; omega
        · omega
      obtain ⟨e, he⟩ : ∃ e, t - j = 2 * e := ⟨(t - j) / 2, by omega⟩
      set M : Mat := ⟨j + e, -q, a, e⟩ with hMdef
      have hdetM : M.det = p := by
        simp only [hMdef, Mat.det]
        have ht' : t = j + 2 * e := by linarith
        rw [ht'] at hq
        have h4' : 4 * (((j : ℤ) + e) * e - -q * a) = 4 * (p : ℤ) := by linear_combination (-1 : ℤ) * hq
        linarith
      have hAM : Ar M ≠ 0 := by
        simp only [hMdef, Ar, show (j : ℤ) + e - e = j by ring]
        rw [if_pos (by omega), if_pos (by omega), if_pos hja', if_pos (by simpa using haC)]
        unfold wChain; split_ifs <;> norm_num
      refine ⟨M, mem_boxF (bound_Ar M p hp' hdetM hAM), ?_, ?_⟩
      · rw [if_pos hdetM]
        exact mul_ne_zero (by exact_mod_cast hAM) (by
          have : M.tr = t := by simp only [hMdef, Mat.tr]; linarith
          rw [this]; exact hh)
      · simp only [triM, hMdef, Mat.tr, Sigma.mk.injEq, heq_eq_eq]
        refine ⟨by linarith, by simp, by simp⟩
    · exact absurd rfl hmt
  · -- the values agree
    intro M _ hM
    obtain ⟨hd, hA⟩ := hnz M hM
    obtain ⟨-, -, -, -, -, -, hv⟩ := Ar_eq_minusTerm hd hA
    rw [if_pos hd, hv]
    simp only [triM]
    push_cast
    ring

theorem sum_idx_eq (w p : ℕ) :
    ∑ x ∈ RH.DeuringCount.idx p, (symTrace w x.1 p : ℂ) *
      ((RH.DeuringCount.minusTerm (4 * p - x.1 ^ 2).toNat x.2.1 (x.2.2 : ℤ) : ℕ) : ℂ) =
    ((RH.LefschetzTau.hasseRange p).map fun t => (symTrace w t p : ℂ) *
      ((RH.DeuringCount.hurMinus12 (4 * p - t ^ 2).toNat : ℕ) : ℂ)).sum := by
  rw [← List.sum_toFinset _ (RH.WeilES.nodup_hasseRange p), RH.DeuringCount.idx, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_sigma, RH.DeuringCount.hurMinus12, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.cast_sum, Finset.mul_sum]

/-- **The elliptic part**: `Σ_{det M = p} E(M) h_w(tr M, p) = 24 Σ_{t² < 4p} h_w(t, p) H(4p − t²)`. -/
theorem Φ_E (w : ℕ) (hw : Even w) (p : ℕ) (hp : 0 < p) :
    Φ w p (sym Er) = 24 * ((RH.WeilES.weightedClassSum p w : ℚ) : ℂ) := by
  rw [Φ_Er w hw (by exact_mod_cast hp), Φ_Ar w p hp, sum_idx_eq, RH.WeilES.weightedClassSum]
  push_cast
  rw [List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_apply]
  rw [RH.WeilES.hurwitzH, RH.DeuringCount.hurwitz12_eq_two_mul_hurMinus12]
  push_cast
  ring

/-! ## The hyperbolic part -/

/-- The support of `H` at a prime `p`: the matrices `(1 b; 0 p)`, `0 ≤ b < p`. -/
theorem Hr_support {p : ℕ} (hp : p.Prime) {M : Mat} (hd : M.det = p) (hH : Hr M ≠ 0) :
    ∃ b : ℕ, b < p ∧ M = ⟨1, b, 0, p⟩ := by
  obtain ⟨a, b, c, d⟩ := M
  simp only [Mat.det] at hd
  simp only [Hr] at hH
  split_ifs at hH with h1 h2 h3 h4 <;> try exact absurd rfl hH
  subst h1
  simp only [mul_zero, sub_zero] at hd
  have hd0 : 0 < d := by
    by_contra hc; push Not at hc
    have : a * d ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h2.le hc
    have : (0 : ℤ) < p := by exact_mod_cast hp.pos
    omega
  have hdvd : a.toNat ∣ p := by
    refine ⟨d.toNat, ?_⟩
    have : ((a.toNat * d.toNat : ℕ) : ℤ) = a * d := by push_cast; rw [Int.toNat_of_nonneg h2.le, Int.toNat_of_nonneg hd0.le]
    exact_mod_cast (this.trans hd).symm
  rcases hp.eq_one_or_self_of_dvd _ hdvd with ha | ha
  · have ha' : a = 1 := by have := Int.toNat_of_nonneg h2.le; rw [ha] at this; omega
    subst ha'
    have hd' : d = p := by linarith
    subst hd'
    refine ⟨b.toNat, ?_, ?_⟩
    · have : b ≤ p - 1 := by omega
      omega
    · have : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (by omega)
      simp [this]
  · exfalso
    have ha' : a = p := by have := Int.toNat_of_nonneg h2.le; rw [ha] at this; omega
    subst ha'
    have hp2 := hp.two_le
    have hd1 : d = 1 := by
      have : (p : ℤ) * d = p * 1 := by linarith
      exact mul_left_cancel₀ (by exact_mod_cast hp.ne_zero) this
    subst hd1
    omega

theorem sum_wNest_hyp (p : ℕ) (hp : 2 ≤ p) :
    ∑ b ∈ Finset.range p, wNest (1 - p) (-(b : ℤ)) 0 = 12 * ((p : ℤ) - 1) := by
  have e : ∀ b ∈ Finset.range p, wNest (1 - p) (-(b : ℤ)) 0 =
      12 - (if b = 0 then 6 else 0) - (if b = p - 1 then 6 else 0) := by
    intro b hb
    have hb' := Finset.mem_range.1 hb
    unfold wNest
    split_ifs <;> omega
  rw [Finset.sum_congr rfl e, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.sum_ite_eq' (Finset.range p) 0, Finset.sum_ite_eq' (Finset.range p) (p - 1)]
  rw [if_pos (Finset.mem_range.2 (by omega)), if_pos (Finset.mem_range.2 (by omega)), Finset.card_range]
  simp
  ring

/-- **The hyperbolic part at a prime**: `Σ_{det M = p} H(M) h_w(tr M, p) = 12 (p − 1) h_w(p + 1, p)`. -/
theorem Φ_H (w : ℕ) {p : ℕ} (hp : p.Prime) :
    Φ w p Hr = 12 * ((p : ℂ) - 1) * (symTrace w (1 + p) p : ℂ) := by
  have hinj : Set.InjOn (fun b : ℕ => (⟨1, b, 0, p⟩ : Mat)) (Finset.range p : Set ℕ) := by
    intro b1 _ b2 _ h
    simp only [Mat.mk.injEq] at h
    exact_mod_cast h.2.1
  unfold Φ
  rw [finsum_eq_sum_of_support_subset _ (s := (Finset.range p).image fun b : ℕ => (⟨1, b, 0, p⟩ : Mat))
    (fun M hM => by
      have := support_Φ_subset w p Hr hM
      obtain ⟨b, hb, rfl⟩ := Hr_support hp this.1 this.2
      exact Finset.mem_image.2 ⟨b, Finset.mem_range.2 hb, rfl⟩), Finset.sum_image hinj]
  have hval : ∀ b ∈ Finset.range p, (if (⟨1, b, 0, p⟩ : Mat).det = p then
      ((Hr ⟨1, b, 0, p⟩ : ℤ) : ℂ) * (symTrace w (⟨1, b, 0, p⟩ : Mat).tr p : ℂ) else 0) =
      ((wNest (1 - p) (-(b : ℤ)) 0 : ℤ) : ℂ) * (symTrace w (1 + p) p : ℂ) := by
    intro b hb
    have hb' := Finset.mem_range.1 hb
    have hdet : (⟨1, b, 0, p⟩ : Mat).det = p := by simp [Mat.det]
    rw [if_pos hdet]
    simp only [Hr, Mat.tr]
    rw [if_pos trivial, if_pos one_pos, if_pos (by omega), if_pos (by omega)]
  rw [Finset.sum_congr rfl hval, ← Finset.sum_mul]
  have := sum_wNest_hyp p hp.two_le
  have h' : ∑ b ∈ Finset.range p, ((wNest (1 - p) (-(b : ℤ)) 0 : ℤ) : ℂ) = 12 * ((p : ℂ) - 1) := by
    rw [← Int.cast_sum, this]; push_cast; ring
  rw [h']

/-- `(p − 1) h_w(p + 1, p) = p^{w+1} − 1`. -/
theorem hyp_value (w p : ℕ) : ((p : ℂ) - 1) * (symTrace w (1 + p) p : ℂ) = (p : ℂ) ^ (w + 1) - 1 := by
  rw [symTrace_cast (1 + p) p 1 p (by push_cast; ring) (by push_cast; ring) w]
  simp only [one_pow, one_mul]
  have : ∑ i ∈ Finset.range (w + 1), (p : ℂ) ^ (w - i) = ∑ i ∈ Finset.range (w + 1), (p : ℂ) ^ i :=
    Finset.sum_range_reflect (fun i => (p : ℂ) ^ i) (w + 1)
  rw [this, mul_comm, geom_sum_mul]

/-! ## The trace of `T̃` on `V_w` and on `W_w` -/

theorem finAt_Tt {p : ℤ} (hp0 : 0 < p) : FinAt p Tt := by
  have e : Tt = sym T1r - sym T2r - sym T3r - sym T4r := rfl
  rw [e]
  exact finAt_sub (finAt_sub (finAt_sub (finAt_of_boxed (boxed_sym bound_T1) hp0)
    (finAt_of_boxed (boxed_sym bound_T2) hp0)) (finAt_of_boxed (boxed_sym bound_T3) hp0))
    (finAt_of_boxed (boxed_sym bound_T4) hp0)

/-- **Property (C), the trace of Popa–Zagier's `T̃_p` on `V_w`**, for every prime `p` and even `w`:
`tr(24 T̃_p | V_w) = 24 (−Σ_{t² < 4p} h_w(t, p) H(4p − t²) + p^{w+1} − 1)`. -/
theorem trace_V (w : ℕ) (hw : Even w) {p : ℕ} (hp : p.Prime) :
    LinearMap.trace ℂ _ (hk w p Tt) =
      24 * (-((RH.WeilES.weightedClassSum p w : ℚ) : ℂ) + ((p : ℂ) ^ (w + 1) - 1)) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  rw [trace_hk w hp0.ne' (finAt_Tt hp0), Φ_Tt w hw hp0, Φ_E w hw p hp.pos,
    Φ_sym w hw (finAt_of_boxed bound_H hp0), Φ_H w hp, ← hyp_value w p]
  ring

/-- **The trace of `T̃_p` on the period polynomials `W_w`** (Popa–Zagier's Proposition 3 with (C)), for every prime
`p` and even `w ≥ 2`: `tr(24 T̃_p | W_w) = 24 (−Σ_t h_w(t, p) H(4p − t²) + p^{w+1} − 1)`. -/
theorem trace_W (w : ℕ) (hw : Even w) (hw0 : w ≠ 0) {p : ℕ} (hp : p.Prime) :
    LinearMap.trace ℂ (Asub w ⊓ Bsub w : Submodule ℂ (degreeLT ℂ (w + 1)))
      ((hk w p Tt).restrict (mapsTo_inf (maps_A_B w (by exact_mod_cast hp.ne_zero) hw (by exact_mod_cast hp.pos))
        (maps_B_A w (by exact_mod_cast hp.ne_zero) hw (by exact_mod_cast hp.pos)))) =
      24 * (-((RH.WeilES.weightedClassSum p w : ℚ) : ℂ) + ((p : ℂ) ^ (w + 1) - 1)) := by
  rw [← trace_W_eq_trace_V w (by exact_mod_cast hp.ne_zero) hw hw0 (by exact_mod_cast hp.pos), trace_V w hw hp]

end RH.EichlerSelberg
