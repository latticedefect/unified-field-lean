import Vendor.Whole.Dec29.EichlerSelberg.PropA

/-!
# Property (A) at a prime: the orbit sums of `(1 − S)T̃` and of `T^∞(1 − S)` agree

`T^∞ = Σ_{b < p} (1 b; 0 p) + (p 0; 0 1)` (`Tinf`, times `12`, even). Its `(1 − S)`-orbit sums are `12` on the orbits with
`c = 0`, `−12` on those with `d = 0`, `0` otherwise (`os_tauP_*`), the same as those of `ζ = (1 − S)T̃`
(`osz_upper`, `osz_lower`, `osz_cd`). So `ζ − T^∞(1 − S)` has all orbit sums zero (**`os_eta`**).
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Mat

/-- `T^∞` at `p`, times `12`: `(1 b; 0 p)`, `0 ≤ b < p`, and `(p 0; 0 1)`. -/
def rawInf (p : ℤ) (M : Mat) : ℤ :=
  if M.c = 0 ∧ M.a = 1 ∧ M.d = p ∧ 0 ≤ M.b ∧ M.b < p then 12
  else if M.c = 0 ∧ M.a = p ∧ M.d = 1 ∧ M.b = 0 then 12 else 0

/-- `T^∞` modulo `±1`. -/
def Tinf (p : ℤ) : Mat → ℤ := sym (rawInf p)

/-- `T^∞(1 − S)`: `M ↦ T^∞(M) − T^∞(MS⁻¹)`. -/
def tauP (p : ℤ) (M : Mat) : ℤ := Tinf p M - Tinf p (M * Si)

theorem rawInf_c {p : ℤ} {M : Mat} (h : M.c ≠ 0) : rawInf p M = 0 := by
  unfold rawInf; rw [if_neg (by tauto), if_neg (by tauto)]

theorem Tinf_c {p : ℤ} {M : Mat} (h : M.c ≠ 0) : Tinf p M = 0 := by
  unfold Tinf sym; rw [rawInf_c h, rawInf_c (by simp; exact h), add_zero]

theorem os_Tinf_c {p : ℤ} {M : Mat} (h : M.c ≠ 0) : os (Tinf p) M = 0 := by
  unfold os
  exact finsum_eq_zero_of_forall_eq_zero fun k => Tinf_c (by simp [shiftT]; exact h)

theorem inBox_rawInf {p : ℤ} (hp : 2 ≤ p) {M : Mat} (h : rawInf p M ≠ 0) : InBox p M := by
  obtain ⟨a, b, c, d⟩ := M
  unfold rawInf at h
  simp only at h
  split_ifs at h with h1 h2
  · obtain ⟨hc, ha, hd, hb0, hb1⟩ := h1
    subst hc ha hd
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [abs_le] <;> constructor <;> omega
  · obtain ⟨hc, ha, hd, hb⟩ := h2
    subst hc ha hd hb
    refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [abs_le] <;> constructor <;> omega
  · exact absurd rfl h

theorem inBox_Tinf {p : ℤ} (hp : 2 ≤ p) {M : Mat} (h : Tinf p M ≠ 0) : InBox p M := by
  unfold Tinf sym at h
  by_cases h1 : rawInf p M = 0
  · rw [h1, zero_add] at h
    simpa [neg_neg'] using inBox_neg (inBox_rawInf hp h)
  · exact inBox_rawInf hp h1

theorem inBox_mul_Si {n : ℤ} {M : Mat} (h : InBox n (M * Si)) : InBox n M := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [Si] at h1 h2 h3 h4
  exact ⟨h2, by simpa using h1, h4, by simpa using h3⟩

theorem inBox_tauP {p : ℤ} (hp : 2 ≤ p) {M : Mat} (h : tauP p M ≠ 0) : InBox p M := by
  unfold tauP at h
  by_cases h1 : Tinf p M = 0
  · exact inBox_mul_Si (inBox_Tinf hp (by intro h2; apply h; rw [h1, h2]; ring))
  · exact inBox_Tinf hp h1

theorem finAt_tauP {p : ℤ} (hp : 2 ≤ p) : FinAt p (tauP p) :=
  (finite_inBox p).subset fun M hM => inBox_tauP hp hM.2

theorem finAt_Tinf {p : ℤ} (hp : 2 ≤ p) : FinAt p (Tinf p) :=
  (finite_inBox p).subset fun M hM => inBox_Tinf hp hM.2

/-! ## The orbit sums of `T^∞` -/

theorem os_Tinf_neg {p : ℤ} (M : Mat) : os (Tinf p) (-M) = os (Tinf p) M := by
  rw [← os_negArg]; exact os_congr (fun N => sym_neg _ N) M

/-- `T^∞` meets every orbit with `c = 0` in exactly one matrix (at a prime). -/
theorem os_Tinf_upper {p : ℕ} (hp : p.Prime) {M : Mat} (hd : M.det = p) (hc : M.c = 0) : os (Tinf p) M = 12 := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℤ) < p := by omega
  wlog ha : 0 < M.a generalizing M
  · have ha0 : M.a ≠ 0 := by intro h0; apply hp0.ne'; rw [← hd, Mat.det, h0, hc]; ring
    rw [← os_Tinf_neg]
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
  unfold os
  rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h1
  · have ha1 : a = 1 := by have := Int.toNat_of_nonneg ha.le; rw [h1] at this; omega
    subst ha1
    have hdp : d = p := by linarith
    subst hdp
    -- the one shift landing in `0 ≤ b < p`
    obtain ⟨q, r, hbqr, hr0, hr1⟩ : ∃ q r : ℤ, b = q * p + r ∧ 0 ≤ r ∧ r < p :=
      ⟨b / p, b % p, by linarith [Int.emod_add_ediv_mul b p], Int.emod_nonneg b hp0.ne', Int.emod_lt_of_pos b hp0⟩
    have hval : ∀ k : ℤ, Tinf p (shiftT k ⟨1, b, 0, p⟩) = if k = -q then 12 else 0 := by
      intro k
      have hs : shiftT k ⟨1, b, 0, p⟩ = ⟨1, r + (k + q) * p, 0, p⟩ := by
        ext <;> simp [shiftT, hbqr]; ring
      rw [hs]
      unfold Tinf sym rawInf
      simp only [neg_a, neg_b, neg_c, neg_d]
      have hm : (k + q = 0 → (k + q) * p = 0) ∧ (1 ≤ k + q → p ≤ (k + q) * p) ∧
          (k + q ≤ -1 → (k + q) * p ≤ -p) :=
        ⟨fun h => by rw [h]; ring, fun h => by nlinarith, fun h => by nlinarith⟩
      generalize (k + q) * p = m at hm ⊢
      clear hdvd h1 hd hd0 ha hs hbqr
      split_ifs <;> (try simp only [true_and, and_true, and_false, false_and, not_true_eq_false] at *) <;> omega
    rw [finsum_congr hval, finsum_eq_single _ (-q) (fun k hk => if_neg hk), if_pos rfl]
  · have hap : a = p := by have := Int.toNat_of_nonneg ha.le; rw [h1] at this; omega
    subst hap
    have hd1 : d = 1 := by
      have : (p : ℤ) * d = p * 1 := by linarith
      exact mul_left_cancel₀ hp0.ne' this
    subst hd1
    have hval : ∀ k : ℤ, Tinf p (shiftT k ⟨p, b, 0, 1⟩) = if k = -b then 12 else 0 := by
      intro k
      have hs : shiftT k ⟨p, b, 0, 1⟩ = ⟨p, b + k, 0, 1⟩ := by ext <;> simp [shiftT]
      rw [hs]
      unfold Tinf sym rawInf
      simp only [neg_a, neg_b, neg_c, neg_d]
      clear hdvd h1 hd hd0 ha hs
      split_ifs <;> (try simp only [true_and, and_true, and_false, false_and, not_true_eq_false] at *) <;> omega
    rw [finsum_congr hval, finsum_eq_single _ (-b) (fun k hk => if_neg hk), if_pos rfl]

theorem os_tauP {p : ℕ} (hp : p.Prime) {M : Mat} (hd : M.det = p) :
    os (tauP p) M = os zeta M := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (0 : ℤ) < p := by omega
  have hTi := finAt_Tinf hp2
  have hTiS : FinAt p (fun N => Tinf p (N * Si)) := finAt_right hTi S Si S_Si Si_S det_Si
  have e : os (tauP p) M = os (Tinf p) M - os (Tinf p) (M * Si) := by
    rw [← os_right, ← os_sub hp0.ne' hTi hTiS hd]; rfl
  have hMSi : (M * Si).det = p := by rw [det_mul_one det_Si, hd]
  have eSi : M * Si = ⟨-M.b, M.a, -M.d, M.c⟩ := by ext <;> simp [Si]
  rw [e]
  by_cases hc : M.c = 0
  · have hdd : M.d ≠ 0 := by intro h0; apply hp0.ne'; rw [← hd, Mat.det, hc, h0]; ring
    rw [os_Tinf_upper hp hd hc, os_Tinf_c (by rw [eSi]; simpa using hdd), osz_upper hp hd hc]; ring
  · by_cases hdd : M.d = 0
    · rw [os_Tinf_c hc, os_Tinf_upper hp hMSi (by rw [eSi]; simp [hdd]), osz_lower hp hd hdd]; ring
    · rw [os_Tinf_c hc, os_Tinf_c (by rw [eSi]; simpa using hdd), osz_cd hp0 hd hc hdd]; ring

/-- **All orbit sums of `ζ − T^∞(1 − S)` vanish** at a prime `p`. -/
theorem os_eta {p : ℕ} (hp : p.Prime) {M : Mat} (hd : M.det = p) : os (zeta - tauP p) M = 0 := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  rw [os_sub (by omega) (finAt_zeta (by omega)) (finAt_tauP hp2) hd, os_tauP hp hd, sub_self]

end RH.EichlerSelberg
