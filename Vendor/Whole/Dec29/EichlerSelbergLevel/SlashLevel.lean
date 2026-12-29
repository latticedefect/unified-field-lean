import Vendor.Whole.Dec29.EichlerSelbergLevel.OrbitLevel
import Vendor.Whole.Dec29.EichlerSelberg.SlashA

/-!
# Property (A) at every level on functions and polynomials, and the Eisenstein eigenvalue `σ_{w+1}(n)`

As `RH.EichlerSelberg.heckeA_fun`, `heckeA_poly`, `hk_eisP`, with `T^∞_n = Σ_{ad = n, 0 ≤ b < d} (a b; 0 d)`:

* `GsumN w n F = F|T^∞_n = Σ_{ad = n} Σ_{0 ≤ b < d} F|(a b; 0 d)`;
* **`heckeA_fun_level`**, **`heckeA_poly_level`**: for `1`-periodic `F` with `F − F|S = P` on `ℍ`,
  `(P|T̃_n)(z) = (F|T^∞_n)(z) − ((F|T^∞_n)|S)(z)` (`T̃` times `24`), at every `n > 0` and even `w`;
* **`hk_eisP_level`**: `T̃_n (1 − X^w) = 24 σ_{w+1}(n) (1 − X^w)`, `σ_{w+1}(n) = Σ_{d ∣ n} d^{w+1}`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelbergLevel

open RH.EichlerSelberg Mat Polynomial

/-- `F|T^∞_n`: `Σ_{ad = n} Σ_{0 ≤ b < d} F|(a b; 0 d)`. -/
def GsumN (w n : ℕ) (F : ℂ → ℂ) (u : ℂ) : ℂ :=
  ∑ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a), slashF w ⟨a, b, 0, ((n / a : ℕ) : ℤ)⟩ F u

/-- `σ_{w+1}(n) = Σ_{d ∣ n} d^{w+1}`. -/
def sigmaC (w n : ℕ) : ℂ := ∑ d ∈ n.divisors, (d : ℂ) ^ (w + 1)

theorem sum_rawInfN {n : ℕ} (hn : 0 < n) (X : Mat → ℂ) :
    ∑ᶠ N : Mat, (if N.det = n then ((rawInfN n N : ℤ) : ℂ) * X N else 0) =
      12 * ∑ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a), X ⟨a, b, 0, ((n / a : ℕ) : ℤ)⟩ := by
  set S : Finset (Σ _ : ℕ, ℕ) := n.divisors.sigma fun a => Finset.range (n / a) with hS
  set f : (Σ _ : ℕ, ℕ) → Mat := fun x => ⟨x.1, x.2, 0, ((n / x.1 : ℕ) : ℤ)⟩ with hf
  have hinj : Set.InjOn f (S : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
    simp only [hf, Mat.mk.injEq, Nat.cast_inj] at h
    obtain ⟨h1, h2, -, -⟩ := h
    subst h1; subst h2; rfl
  rw [finsum_eq_sum_of_support_subset (s := S.image f) _ (fun N hN => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hN
    obtain ⟨hd, hr⟩ := hN
    have hr' : rawInfN n N ≠ 0 := fun h => hr (by simp [h])
    obtain ⟨a, b, c, d⟩ := N
    unfold rawInfN at hr'
    simp only at hr'
    split_ifs at hr' with h1
    · obtain ⟨hc, ha, hn', hb0, hb1⟩ := h1
      subst hc
      have hd0 : 0 < d := by
        by_contra hcon; push Not at hcon
        have : a * d ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos ha.le hcon
        omega
      have hmul : n = d.toNat * a.toNat := by
        have : ((d.toNat * a.toNat : ℕ) : ℤ) = a * d := by
          push_cast; rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hd0.le]; ring
        exact_mod_cast (hn'.symm.trans this.symm)
      have hq : n / a.toNat = d.toNat := Nat.div_eq_of_eq_mul_left (by omega) hmul
      refine Finset.mem_image.2 ⟨⟨a.toNat, b.toNat⟩, Finset.mem_sigma.2 ⟨Nat.mem_divisors.2
        ⟨⟨d.toNat, by rw [hmul]; ring⟩, by omega⟩, Finset.mem_range.2 (by show b.toNat < n / a.toNat; omega)⟩, ?_⟩
      simp only [hf, hq, Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hd0.le, Int.toNat_of_nonneg hb0]
    · exact absurd rfl hr')]
  rw [Finset.sum_image hinj, hS, Finset.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have ha0 : 0 < a := Nat.pos_of_mem_divisors ha
  have hb' := Finset.mem_range.1 hb
  have hmul : a * (n / a) = n := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)
  have hdet : (f ⟨a, b⟩).det = (n : ℤ) := by
    simp only [hf, Mat.det]; push_cast; rw [mul_zero, sub_zero]; exact_mod_cast hmul
  rw [if_pos hdet]
  have hraw : rawInfN n (f ⟨a, b⟩) = 12 := by
    simp only [hf, rawInfN]
    rw [if_pos ⟨trivial, by exact_mod_cast ha0, by exact_mod_cast hmul, by positivity, by exact_mod_cast hb'⟩]
  rw [hraw]
  push_cast
  rfl

theorem sum_TinfN {n : ℕ} (hn : 0 < n) (X : Mat → ℂ) (hX : ∀ N, X (-N) = X N) :
    ∑ᶠ N : Mat, (if N.det = n then ((TinfN n N : ℤ) : ℂ) * X N else 0) =
      24 * ∑ a ∈ n.divisors, ∑ b ∈ Finset.range (n / a), X ⟨a, b, 0, ((n / a : ℕ) : ℤ)⟩ := by
  have hfin : ∀ f : Mat → ℤ, FinAt n f →
      (Function.support fun N : Mat => if N.det = n then ((f N : ℤ) : ℂ) * X N else 0).Finite := by
    intro f hf
    refine hf.subset fun N hN => ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hN
    exact ⟨hN.1, fun h => hN.2 (by simp [h])⟩
  have hr : FinAt n (rawInfN n) := (finite_inBox n).subset fun N hN => inBox_rawInfN hN.2
  have hr' : FinAt n (fun N => rawInfN n (-N)) := finAt_comp hr (Equiv.neg Mat) (fun N => det_neg N)
  have e : ∀ N : Mat, (if N.det = n then ((TinfN n N : ℤ) : ℂ) * X N else 0) =
      (if N.det = n then ((rawInfN n N : ℤ) : ℂ) * X N else 0) +
        (if N.det = n then ((rawInfN n (-N) : ℤ) : ℂ) * X N else 0) := by
    intro N; split_ifs <;> simp [TinfN, sym, add_mul]
  rw [finsum_congr e, finsum_add_distrib (hfin _ hr) (hfin _ hr')]
  have e2 : (∑ᶠ N : Mat, if N.det = n then ((rawInfN n (-N) : ℤ) : ℂ) * X N else 0) =
      ∑ᶠ N : Mat, if N.det = n then ((rawInfN n N : ℤ) : ℂ) * X N else 0 := by
    rw [← finsum_comp_equiv (Equiv.neg Mat)]
    refine finsum_congr fun N => ?_
    simp only [Equiv.neg_apply, det_neg, neg_neg', hX]
  rw [e2, sum_rawInfN hn]
  ring

/-- **Property (A) on `1`-periodic functions at level `n`**, even `w`: for `z ∈ ℍ`,
`Σ_{det M = n} T̃(M) ((F − F|S)|M)(z) = 24 ((F|T^∞_n)(z) − ((F|T^∞_n)|S)(z))`. -/
theorem heckeA_fun_level (w : ℕ) (hw : Even w) {n : ℕ} (hn : 0 < n) {F : ℂ → ℂ} (hF : ∀ u, F (u + 1) = F u)
    {z : ℂ} (hz : 0 < z.im) :
    ∑ᶠ M : Mat, (if M.det = n then ((Tt M : ℤ) : ℂ) * (slashF w M F z - slashF w M (slashF w S F) z) else 0) =
      24 * (GsumN w n F z - z ^ w * GsumN w n F (-1 / z)) := by
  have hn0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hp0 : (n : ℤ) ≠ 0 := hn0.ne'
  set Φ : Mat → ℂ := fun M => slashF w M F z with hΦ
  have hfin : ∀ f : Mat → ℤ, FinAt n f →
      (Function.support fun N : Mat => if N.det = n then ((f N : ℤ) : ℂ) * Φ N else 0).Finite := by
    intro f hf
    refine hf.subset fun N hN => ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hN
    exact ⟨hN.1, fun h => hN.2 (by simp [h])⟩
  have hη : FinAt n (zeta - tauN n) := finAt_sub (finAt_zeta hn0) (finAt_tauN n)
  have hprin := orbit_principle hp0 hη hn0.le
    (fun M hM h => by
      by_cases h1 : zeta M = 0
      · exact inBox_tauN (by intro h2; apply h; simp [h1, h2])
      · exact bound_zeta hn0 M hM h1)
    (fun M hM => os_eta_level hn0 hM) Φ (fun M => slashF_shiftT w M hF z)
  have hprin' : ∑ᶠ M : Mat, (if M.det = n then (((zeta - tauN n) M : ℤ) : ℂ) * Φ M else 0) = 0 := by
    refine Eq.trans (finsum_congr fun M => ?_) hprin
    split_ifs <;> simp [zsmul_eq_mul]
  have hz' : z.im ≠ 0 := hz.ne'
  have e1 : ∀ M : Mat, (if M.det = n then (((zeta - tauN n) M : ℤ) : ℂ) * Φ M else 0) =
      ((if M.det = n then ((Tt M : ℤ) : ℂ) * Φ M else 0) - (if M.det = n then ((Tt (Si * M) : ℤ) : ℂ) * Φ M else 0)) -
      ((if M.det = n then ((TinfN n M : ℤ) : ℂ) * Φ M else 0) -
        (if M.det = n then ((TinfN n (M * Si) : ℤ) : ℂ) * Φ M else 0)) := by
    intro M; split_ifs <;> simp [zeta, tauN] <;> ring
  have hTt : FinAt n Tt := (finite_inBox n).subset fun M hM => bound_Tt hn0 M hM.1 hM.2
  have hTtS : FinAt n (fun M => Tt (Si * M)) := finAt_left hTt S Si S_Si Si_S det_Si
  have hTi : FinAt n (TinfN n) := finAt_TinfN n
  have hTiS : FinAt n (fun M => TinfN n (M * Si)) := finAt_right hTi S Si S_Si Si_S det_Si
  rw [finsum_congr e1, finsum_sub_distrib ((hfin _ hTt).union (hfin _ hTtS) |>.subset
      (Function.support_sub _ _)) ((hfin _ hTi).union (hfin _ hTiS) |>.subset (Function.support_sub _ _)),
    finsum_sub_distrib (hfin _ hTt) (hfin _ hTtS), finsum_sub_distrib (hfin _ hTi) (hfin _ hTiS)] at hprin'
  have r1 : (∑ᶠ M : Mat, if M.det = n then ((Tt (Si * M) : ℤ) : ℂ) * Φ M else 0) =
      ∑ᶠ N : Mat, if N.det = n then ((Tt N : ℤ) : ℂ) * slashF w N (slashF w S F) z else 0 := by
    rw [← finsum_comp_equiv (leftEquiv S Si S_Si Si_S)]
    refine finsum_congr fun N => ?_
    simp only [leftEquiv, Equiv.coe_fn_mk, ← mul_assoc', Si_S, one_mul', det_mul, det_S, one_mul, hΦ]
    split_ifs with hN
    · rw [slashF_mul w (by rw [det_S]; norm_num) (by rw [hN]; exact hp0) F hz']
    · rfl
  have r2 : (∑ᶠ M : Mat, if M.det = n then ((TinfN n (M * Si) : ℤ) : ℂ) * Φ M else 0) =
      z ^ w * ∑ᶠ N : Mat, if N.det = n then ((TinfN n N : ℤ) : ℂ) * slashF w N F (-1 / z) else 0 := by
    rw [← finsum_comp_equiv (rightEquiv S Si S_Si Si_S), mul_finsum]
    refine finsum_congr fun N => ?_
    simp only [rightEquiv, Equiv.coe_fn_mk, mul_assoc', S_Si, mul_one', det_mul, det_S, mul_one, hΦ]
    split_ifs with hN
    · rw [← slashF_mul w (by rw [hN]; exact hp0) (by rw [det_S]; norm_num) F hz', slashF_S]; ring
    · simp
  rw [r1, r2, sum_TinfN hn _ (fun N => slashF_neg w hw N F z),
    sum_TinfN hn _ (fun N => slashF_neg w hw N F (-1 / z))] at hprin'
  have e2 : ∀ M : Mat, (if M.det = n then ((Tt M : ℤ) : ℂ) * (slashF w M F z - slashF w M (slashF w S F) z) else 0) =
      (if M.det = n then ((Tt M : ℤ) : ℂ) * Φ M else 0) -
        (if M.det = n then ((Tt M : ℤ) : ℂ) * slashF w M (slashF w S F) z else 0) := by
    intro M; split_ifs <;> simp [hΦ, mul_sub]
  have hfin2 : (Function.support fun N : Mat =>
      if N.det = n then ((Tt N : ℤ) : ℂ) * slashF w N (slashF w S F) z else 0).Finite := by
    refine hTt.subset fun N hN => ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hN
    exact ⟨hN.1, fun h => hN.2 (by simp [h])⟩
  rw [finsum_congr e2, finsum_sub_distrib (hfin _ hTt) hfin2]
  unfold GsumN
  linear_combination hprin'

/-- **Property (A) on polynomials at level `n`**: if `F` is `1`-periodic and `F − F|S = P` on `ℍ`, then
`(P|T̃_n)(z) = (F|T^∞_n)(z) − ((F|T^∞_n)|S)(z)` for `z ∈ ℍ` (`T̃` times `24`). -/
theorem heckeA_poly_level (w : ℕ) (hw : Even w) {n : ℕ} (hn : 0 < n) {F : ℂ → ℂ} (hF : ∀ u, F (u + 1) = F u)
    (P : Polynomial.degreeLT ℂ (w + 1)) (hFP : ∀ u : ℂ, 0 < u.im → F u - slashF w S F u = (P : ℂ[X]).eval u)
    {z : ℂ} (hz : 0 < z.im) :
    ((hk w n Tt P : Polynomial.degreeLT ℂ (w + 1)) : ℂ[X]).eval z =
      24 * (GsumN w n F z - z ^ w * GsumN w n F (-1 / z)) := by
  have hp0 : (0 : ℤ) < n := by exact_mod_cast hn
  have hTt : FinAt n Tt := (finite_inBox n).subset fun M hM => bound_Tt hp0 M hM.1 hM.2
  rw [hk_eval w hTt, ← heckeA_fun_level w hw hn hF hz]
  refine finsum_congr fun M => ?_
  split_ifs with hM
  · congr 1
    have hMp : 0 < M.det := by rw [hM]; exact hp0
    rw [← slashF_poly w M (natDegree_le_of_mem P.2) (den_ne_zero hMp.ne' hz.ne'),
      slashF_congr hMp (fun u hu => (hFP u hu).symm) hz w, slashF_sub]
  · rfl

theorem GsumN_one (w n : ℕ) (u : ℂ) : GsumN w n (fun _ => 1) u = sigmaC w n := by
  unfold GsumN sigmaC
  rw [← Nat.sum_div_divisors n (fun d => (d : ℂ) ^ (w + 1))]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [slashF, Int.cast_zero, zero_mul, zero_add, Int.cast_natCast, mul_one, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]
  ring

/-- **The Eisenstein line at level `n`**: `T̃_n (1 − X^w) = 24 σ_{w+1}(n) (1 − X^w)`, even `w`, every `n > 0`. -/
theorem hk_eisP_level (w : ℕ) (hw : Even w) {n : ℕ} (hn : 0 < n) :
    hk w n Tt (eisP w) = (24 * sigmaC w n) • eisP w := by
  apply Subtype.ext
  apply eq_of_eval_upper
  intro z hz
  rw [heckeA_poly_level w hw hn (F := fun _ => 1) (fun _ => rfl) (eisP w) (fun u _ => by simp [eisP, slashF_S]) hz,
    GsumN_one, GsumN_one]
  simp [eisP]
  ring

end RH.EichlerSelbergLevel
