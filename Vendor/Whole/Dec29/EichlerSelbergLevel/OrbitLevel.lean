import Vendor.Whole.Dec29.EichlerSelberg.HeckeA

/-!
# Property (A) at every level: the orbit sums of `(1 − S)T̃_n` and of `T^∞_n(1 − S)` agree

At a prime this is `RH.EichlerSelberg.os_eta`. The relations `osz_S`, `osz_U`, `osz_T` and the descent `osz_cd` (orbits with
`cd ≠ 0` have sum `0`) hold at every determinant `n > 0`; only the upper triangular orbits used primality. Here:

* `zeta_upper_val`: `ζ = (1 − S)T̃` at `(a x; 0 d)`, `a, d > 0`, is supported on the window `[x₀, x₀ + d]`, `x₀ = −min(a, d)`:
  `12` inside, and the two ends sum to `12` (`6 + 6`, or `4 + 8` when `a = d`);
* `finsum_window`: a function supported on a window of length `d`, constant `c` inside and with ends summing to `c`, sums
  to `c` along every residue class mod `d`;
* **`osz_upper_level`**, **`osz_lower_level`**: the orbit sums of `ζ` are `12` on every orbit with `c = 0` and `−12` on
  every orbit with `d = 0`, at every determinant `n > 0`;
* `TinfN n`: `T^∞_n = Σ_{ad = n, 0 ≤ b < d} (a b; 0 d)` (times `12`, even); it meets every upper triangular orbit once
  (`os_TinfN_upper`);
* **`os_eta_level`**: all orbit sums of `ζ − T^∞_n(1 − S)` vanish at det `n`.
-/

set_option autoImplicit false
set_option linter.unusedTactic false

noncomputable section

namespace RH.EichlerSelbergLevel

open RH.EichlerSelberg Mat

/-! ## `ζ` on the upper triangular matrices -/

set_option maxHeartbeats 800000 in
/-- **`ζ` at `(a x; 0 d)`**: the window `[−min(a, d), d − min(a, d)]`, `12` inside, ends `6, 6` (`4, 8` when `a = d`). -/
theorem zeta_upper_val (a d x : ℤ) (ha : 0 < a) (hd : 0 < d) :
    zeta ⟨a, x, 0, d⟩ =
      if x < -min a d ∨ d - min a d < x then 0
      else if x = -min a d then (if a = d then 4 else 6)
      else if x = d - min a d then (if a = d then 8 else 6) else 12 := by
  rw [zeta_eval]
  simp only [Tt, sym, T1r, T2r, T3r, T4r, wNest, wChain, neg_a, neg_b, neg_c, neg_d]
  repeat' (first | (exfalso; omega) | split | omega)

/-- **A window sums to its value along every residue class**: if `g` vanishes off `[x₀, x₀ + d]`, is `c` inside and
`g(x₀) + g(x₀ + d) = c`, then `Σ_k g(b + kd) = c`. -/
theorem finsum_window {d : ℤ} (hd : 0 < d) (x0 b c : ℤ) (g : ℤ → ℤ) (h0 : ∀ x, x < x0 → g x = 0)
    (h1 : ∀ x, x0 + d < x → g x = 0) (hin : ∀ x, x0 < x → x < x0 + d → g x = c) (hend : g x0 + g (x0 + d) = c) :
    ∑ᶠ k : ℤ, g (b + k * d) = c := by
  set r := (b - x0 - 1) % d with hr
  set q := (b - x0 - 1) / d with hq
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hd.ne'
  have hr1 : r < d := Int.emod_lt_of_pos _ hd
  have hqr : r + d * q = b - x0 - 1 := by rw [mul_comm]; exact Int.emod_add_ediv_mul _ _
  have hk : ∀ k : ℤ, b + k * d = x0 + 1 + r + (k + q) * d := fun k => by linear_combination -hqr
  rw [finsum_eq_sum_of_support_subset (s := {-q, -q - 1}) _ (fun k hk' => by
    simp only [Function.mem_support, ne_eq] at hk'
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hne
    push Not at hne
    apply hk'
    rw [hk k]
    rcases lt_or_gt_of_ne hne.1 with h | h
    · -- `k + q ≤ −2`
      have hj : k + q ≤ -2 := by omega
      have : (k + q) * d ≤ -2 * d := by nlinarith
      exact h0 _ (by linarith)
    · have hj : 1 ≤ k + q := by omega
      have : d ≤ (k + q) * d := by nlinarith
      exact h1 _ (by linarith))]
  rw [Finset.sum_pair (by omega), hk (-q), hk (-q - 1)]
  simp only [neg_add_cancel, zero_mul, add_zero, show -q - 1 + q = -1 by ring, _root_.neg_one_mul]
  rcases lt_or_eq_of_le (show r ≤ d - 1 by omega) with hlt | heq
  · rw [hin _ (by omega) (by omega), h0 _ (by omega), add_zero]
  · rw [heq, show x0 + 1 + (d - 1) = x0 + d by ring, show x0 + d + -d = x0 by ring, add_comm]
    exact hend

/-- **The orbit sum of `ζ` on `(a b; 0 d)`, `a, d > 0`, is `12`.** -/
theorem os_zeta_upper (a b d : ℤ) (ha : 0 < a) (hd : 0 < d) : os zeta ⟨a, b, 0, d⟩ = 12 := by
  unfold os
  have hs : ∀ k : ℤ, shiftT k ⟨a, b, 0, d⟩ = ⟨a, b + k * d, 0, d⟩ := fun k => by ext <;> simp [shiftT]
  simp only [hs]
  refine finsum_window hd (-min a d) b 12 (fun x => zeta ⟨a, x, 0, d⟩) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx1 hx2 => ?_) ?_
  · rw [zeta_upper_val a d x ha hd, if_pos (Or.inl hx)]
  · rw [zeta_upper_val a d x ha hd, if_pos (Or.inr (by omega))]
  · rw [zeta_upper_val a d x ha hd, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · have e0 : zeta ⟨a, -min a d, 0, d⟩ = if a = d then 4 else 6 := by
      rw [zeta_upper_val a d _ ha hd]; split_ifs <;> omega
    have e1 : zeta ⟨a, -min a d + d, 0, d⟩ = if a = d then 8 else 6 := by
      rw [zeta_upper_val a d _ ha hd]; split_ifs <;> omega
    show zeta ⟨a, -min a d, 0, d⟩ + zeta ⟨a, -min a d + d, 0, d⟩ = 12
    rw [e0, e1]; split_ifs <;> norm_num

/-- **`a = 12` on every orbit with `c = 0`**, at every determinant `n > 0`. -/
theorem osz_upper_level {n : ℤ} (hn : 0 < n) {M : Mat} (hd : M.det = n) (hc : M.c = 0) : os zeta M = 12 := by
  wlog ha : 0 < M.a generalizing M
  · have ha0 : M.a ≠ 0 := by intro h0; apply hn.ne'; rw [← hd, Mat.det, h0, hc]; ring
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
  exact os_zeta_upper a b d ha hd0

/-- **`a = −12` on every orbit with `d = 0`**, at every determinant `n > 0`. -/
theorem osz_lower_level {n : ℤ} (hn : 0 < n) {M : Mat} (hd : M.det = n) (hdd : M.d = 0) : os zeta M = -12 := by
  have h1 := osz_S hn hd
  have h2 := osz_upper_level hn (M := M * S) (by rw [det_mul_one det_S, hd]) (by simp [S, hdd])
  linarith

/-! ## `T^∞_n` -/

/-- `T^∞_n` (times `12`): `(a b; 0 d)` with `ad = n`, `a > 0`, `0 ≤ b < d`. -/
def rawInfN (n : ℤ) (M : Mat) : ℤ := if M.c = 0 ∧ 0 < M.a ∧ M.a * M.d = n ∧ 0 ≤ M.b ∧ M.b < M.d then 12 else 0

/-- `T^∞_n` modulo `±1`. -/
def TinfN (n : ℤ) : Mat → ℤ := sym (rawInfN n)

/-- `T^∞_n(1 − S)`. -/
def tauN (n : ℤ) (M : Mat) : ℤ := TinfN n M - TinfN n (M * Si)

theorem rawInfN_c {n : ℤ} {M : Mat} (h : M.c ≠ 0) : rawInfN n M = 0 := by
  unfold rawInfN; rw [if_neg (by tauto)]

theorem TinfN_c {n : ℤ} {M : Mat} (h : M.c ≠ 0) : TinfN n M = 0 := by
  unfold TinfN sym; rw [rawInfN_c h, rawInfN_c (by simp; exact h), add_zero]

theorem os_TinfN_c {n : ℤ} {M : Mat} (h : M.c ≠ 0) : os (TinfN n) M = 0 := by
  unfold os
  exact finsum_eq_zero_of_forall_eq_zero fun k => TinfN_c (by simp [shiftT]; exact h)

theorem inBox_rawInfN {n : ℤ} {M : Mat} (h : rawInfN n M ≠ 0) : InBox n M := by
  obtain ⟨a, b, c, d⟩ := M
  unfold rawInfN at h
  simp only at h
  split_ifs at h with h1
  · obtain ⟨hc, ha, hn, hb0, hb1⟩ := h1
    subst hc hn
    have hd0 : 0 < d := by omega
    have h1 : a ≤ a * d := by nlinarith
    have h2 : d ≤ a * d := by nlinarith
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [abs_le] <;> constructor <;> nlinarith
  · exact absurd rfl h

theorem inBox_TinfN {n : ℤ} {M : Mat} (h : TinfN n M ≠ 0) : InBox n M := by
  unfold TinfN sym at h
  by_cases h1 : rawInfN n M = 0
  · rw [h1, zero_add] at h
    simpa [neg_neg'] using inBox_neg (inBox_rawInfN h)
  · exact inBox_rawInfN h1

theorem inBox_tauN {n : ℤ} {M : Mat} (h : tauN n M ≠ 0) : InBox n M := by
  unfold tauN at h
  by_cases h1 : TinfN n M = 0
  · exact inBox_mul_Si (inBox_TinfN (by intro h2; apply h; rw [h1, h2]; ring))
  · exact inBox_TinfN h1

theorem finAt_tauN (n : ℤ) : FinAt n (tauN n) := (finite_inBox n).subset fun _ hM => inBox_tauN hM.2

theorem finAt_TinfN (n : ℤ) : FinAt n (TinfN n) := (finite_inBox n).subset fun _ hM => inBox_TinfN hM.2

theorem os_TinfN_neg {n : ℤ} (M : Mat) : os (TinfN n) (-M) = os (TinfN n) M := by
  rw [← os_negArg]; exact os_congr (fun N => sym_neg _ N) M

/-- **`T^∞_n` meets every orbit with `c = 0` once.** -/
theorem os_TinfN_upper {n : ℤ} (hn : 0 < n) {M : Mat} (hd : M.det = n) (hc : M.c = 0) : os (TinfN n) M = 12 := by
  wlog ha : 0 < M.a generalizing M
  · have ha0 : M.a ≠ 0 := by intro h0; apply hn.ne'; rw [← hd, Mat.det, h0, hc]; ring
    rw [← os_TinfN_neg]
    exact this (by rw [det_neg, hd]) (by simp [hc]) (by simp; omega)
  obtain ⟨a, b, c, d⟩ := M
  simp only [Mat.det] at hd hc ha
  subst hc
  simp only [mul_zero, sub_zero] at hd
  have hd0 : 0 < d := by
    by_contra h; push Not at h
    have : a * d ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos ha.le h
    omega
  unfold os
  have hs : ∀ k : ℤ, shiftT k ⟨a, b, 0, d⟩ = ⟨a, b + k * d, 0, d⟩ := fun k => by ext <;> simp [shiftT]
  simp only [hs]
  have hval : ∀ x : ℤ, TinfN n ⟨a, x, 0, d⟩ = if 0 ≤ x ∧ x < d then 12 else 0 := by
    intro x
    unfold TinfN sym rawInfN
    simp only [neg_a, neg_b, neg_c, neg_d, neg_zero, true_and]
    have hneg : ¬ (0 < -a ∧ -a * -d = n ∧ 0 ≤ -x ∧ -x < -d) := by omega
    rw [if_neg hneg, add_zero]
    by_cases hx : 0 ≤ x ∧ x < d
    · rw [if_pos ⟨ha, hd, hx.1, hx.2⟩, if_pos hx]
    · rw [if_neg (by tauto), if_neg hx]
  refine finsum_window hd0 (-1) b 12 (fun x => TinfN n ⟨a, x, 0, d⟩) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx1 hx2 => ?_) ?_
  · simp only [hval]; rw [if_neg (by omega)]
  · simp only [hval]; rw [if_neg (by omega)]
  · simp only [hval]; rw [if_pos (by omega)]
  · simp only [hval]; rw [if_neg (by omega), if_pos (by omega)]; norm_num

theorem os_tauN {n : ℤ} (hn : 0 < n) {M : Mat} (hd : M.det = n) : os (tauN n) M = os zeta M := by
  have hTi := finAt_TinfN n
  have hTiS : FinAt n (fun N => TinfN n (N * Si)) := finAt_right hTi S Si S_Si Si_S det_Si
  have e : os (tauN n) M = os (TinfN n) M - os (TinfN n) (M * Si) := by
    rw [← os_right, ← os_sub hn.ne' hTi hTiS hd]; rfl
  have hMSi : (M * Si).det = n := by rw [det_mul_one det_Si, hd]
  have eSi : M * Si = ⟨-M.b, M.a, -M.d, M.c⟩ := by ext <;> simp [Si]
  rw [e]
  by_cases hc : M.c = 0
  · have hdd : M.d ≠ 0 := by intro h0; apply hn.ne'; rw [← hd, Mat.det, hc, h0]; ring
    rw [os_TinfN_upper hn hd hc, os_TinfN_c (by rw [eSi]; simpa using hdd), osz_upper_level hn hd hc]; ring
  · by_cases hdd : M.d = 0
    · rw [os_TinfN_c hc, os_TinfN_upper hn hMSi (by rw [eSi]; simp [hdd]), osz_lower_level hn hd hdd]; ring
    · rw [os_TinfN_c hc, os_TinfN_c (by rw [eSi]; simpa using hdd), osz_cd hn hd hc hdd]; ring

/-- **All orbit sums of `ζ − T^∞_n(1 − S)` vanish**, at every determinant `n > 0`. -/
theorem os_eta_level {n : ℤ} (hn : 0 < n) {M : Mat} (hd : M.det = n) : os (zeta - tauN n) M = 0 := by
  rw [os_sub hn.ne' (finAt_zeta hn) (finAt_tauN n) hd, os_tauN hn hd, sub_self]

end RH.EichlerSelbergLevel
