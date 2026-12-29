import Vendor.Whole.Dec29.EichlerSelberg.HeckeA

/-!
# Property (A) on functions: `(F − F|S)|T̃ = (F|T^∞)|(1 − S)` for every `1`-periodic `F`

`F|M (z) = (cz + d)^w F((az + b)/(cz + d))` (`slashF`). For `F(z + 1) = F(z)` the function `M ↦ F|M (z)` is
`T`-invariant, so by the orbit principle and `os_eta` the formal sum `ζ − T^∞(1 − S)` kills it. Unfolding
`ζ = (1 − S)T̃` and `T^∞(1 − S)` by reindexing (`M = SN`, `M = NS`) gives **`heckeA_fun`**, and on polynomials
(`F − F|S = P` on `ℍ`) **`heckeA_poly`**: `(P|T̃)(z) = (G − G|S)(z)`, `G = F|T^∞ = Σ_{b < p} F|(1 b; 0 p) + F|(p 0; 0 1)`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.EichlerSelberg

open Mat Polynomial

/-- The weight `−w` slash of a function: `F|M (z) = (cz + d)^w F((az + b)/(cz + d))`. -/
def slashF (w : ℕ) (M : Mat) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  ((M.c : ℂ) * z + M.d) ^ w * F (((M.a : ℂ) * z + M.b) / ((M.c : ℂ) * z + M.d))

theorem slashF_shiftT (w : ℕ) (M : Mat) {F : ℂ → ℂ} (hF : ∀ u, F (u + 1) = F u) (z : ℂ) :
    slashF w (shiftT 1 M) F z = slashF w M F z := by
  unfold slashF shiftT
  simp only [one_mul]
  by_cases h : (M.c : ℂ) * z + M.d = 0
  · simp only [h, div_zero]
  · congr 1
    conv_rhs => rw [← hF]
    congr 1
    push_cast
    field_simp
    ring

theorem slashF_neg (w : ℕ) (hw : Even w) (M : Mat) (F : ℂ → ℂ) (z : ℂ) : slashF w (-M) F z = slashF w M F z := by
  unfold slashF
  simp only [neg_a, neg_b, neg_c, neg_d, Int.cast_neg]
  have e1 : (-(M.c : ℂ) * z + -(M.d : ℂ)) = -((M.c : ℂ) * z + M.d) := by ring
  have e2 : (-(M.a : ℂ) * z + -(M.b : ℂ)) = -((M.a : ℂ) * z + M.b) := by ring
  rw [e1, e2, neg_div_neg_eq, hw.neg_pow]

theorem den_ne_zero {M : Mat} (hM : M.det ≠ 0) {z : ℂ} (hz : z.im ≠ 0) : (M.c : ℂ) * z + M.d ≠ 0 := by
  intro h
  have hi : (M.c : ℝ) * z.im = 0 := by have := congrArg Complex.im h; simpa using this
  rcases mul_eq_zero.1 hi with h1 | h1
  · have hc : M.c = 0 := by exact_mod_cast h1
    have hd : (M.d : ℂ) = 0 := by rw [hc] at h; simpa using h
    have hd' : M.d = 0 := by exact_mod_cast hd
    apply hM; rw [Mat.det, hc, hd']; ring
  · exact hz h1

theorem slashF_mul (w : ℕ) {M N : Mat} (hM : M.det ≠ 0) (hN : N.det ≠ 0) (F : ℂ → ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    slashF w N (slashF w M F) z = slashF w (M * N) F z := by
  have hMN : (M * N).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hM hN
  have hu := den_ne_zero hN hz
  have hv := den_ne_zero hMN hz
  simp only [mul_c, mul_d, mul_a, mul_b, Int.cast_add, Int.cast_mul] at hv ⊢
  unfold slashF
  have hv' : ((M.c : ℂ) * N.a + M.d * N.c) * z + (M.c * N.b + M.d * N.d) ≠ 0 := by
    convert hv using 1
  rw [mob_den (M.c : ℂ) M.d N.a N.b N.c N.d z hu, mob_num (M.a : ℂ) M.b M.c M.d N.a N.b N.c N.d z hu hv',
    ← mul_assoc, ← mul_pow, mul_div_cancel₀ _ hu]
  simp only [mul_a, mul_b, mul_c, mul_d, Int.cast_add, Int.cast_mul]

theorem slashF_S (w : ℕ) (F : ℂ → ℂ) (z : ℂ) : slashF w S F z = z ^ w * F (-1 / z) := by
  unfold slashF; simp [S]

theorem slashF_sub (w : ℕ) (M : Mat) (F G : ℂ → ℂ) (z : ℂ) :
    slashF w M (fun u => F u - G u) z = slashF w M F z - slashF w M G z := by
  unfold slashF; ring

/-- `M z ∈ ℍ` for `det M > 0`. -/
theorem im_mobius_pos {M : Mat} (hM : 0 < M.det) {z : ℂ} (hz : 0 < z.im) :
    0 < (((M.a : ℂ) * z + M.b) / ((M.c : ℂ) * z + M.d)).im := by
  have hden := den_ne_zero hM.ne' hz.ne'
  rw [Complex.div_im]
  have hns : 0 < Complex.normSq ((M.c : ℂ) * z + M.d) := Complex.normSq_pos.2 hden
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero, add_zero, mul_zero]
  have key : ((M.a : ℝ) * z.im) * ((M.c : ℝ) * z.re + M.d) - ((M.a : ℝ) * z.re + M.b) * ((M.c : ℝ) * z.im) =
      (M.det : ℝ) * z.im := by
    simp only [Mat.det, Int.cast_sub, Int.cast_mul]; ring
  rw [← sub_div, key]
  exact div_pos (mul_pos (by exact_mod_cast hM) hz) hns

/-- The slash depends only on the values of `F` on `ℍ`. -/
theorem slashF_congr {M : Mat} (hM : 0 < M.det) {F G : ℂ → ℂ} (h : ∀ u, 0 < u.im → F u = G u) {z : ℂ}
    (hz : 0 < z.im) (w : ℕ) : slashF w M F z = slashF w M G z := by
  unfold slashF; rw [h _ (im_mobius_pos hM hz)]

/-- On a polynomial the slash is the action on `V_w`. -/
theorem slashF_poly (w : ℕ) (M : Mat) {P : ℂ[X]} (hP : P.natDegree ≤ w) {z : ℂ} (hz : (M.c : ℂ) * z + M.d ≠ 0) :
    slashF w M (fun u => P.eval u) z = (actL w (toC M) P).eval z := by
  rw [eval_actL w (toC M) hP (by simpa [toC] using hz)]
  simp [slashF, toC]

/-! ## `T^∞` as a sum -/

/-- `F|T^∞`: `Σ_{b < p} F|(1 b; 0 p) + F|(p 0; 0 1)`. -/
def Gsum (w p : ℕ) (F : ℂ → ℂ) (u : ℂ) : ℂ :=
  ∑ b ∈ Finset.range p, slashF w ⟨1, b, 0, p⟩ F u + slashF w ⟨p, 0, 0, 1⟩ F u

theorem sum_rawInf {p : ℕ} (hp : p.Prime) (X : Mat → ℂ) :
    ∑ᶠ N : Mat, (if N.det = p then ((rawInf p N : ℤ) : ℂ) * X N else 0) =
      12 * (∑ b ∈ Finset.range p, X ⟨1, b, 0, p⟩ + X ⟨p, 0, 0, 1⟩) := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hinj : Set.InjOn (fun b : ℕ => (⟨1, b, 0, p⟩ : Mat)) (Finset.range p : Set ℕ) := by
    intro b1 _ b2 _ h; simp only [Mat.mk.injEq] at h; exact_mod_cast h.2.1
  have hdisj : Disjoint ((Finset.range p).image fun b : ℕ => (⟨1, b, 0, p⟩ : Mat)) {(⟨p, 0, 0, 1⟩ : Mat)} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_image]
    rintro ⟨b, _, hb⟩
    simp only [Mat.mk.injEq] at hb
    omega
  rw [finsum_eq_sum_of_support_subset (s := ((Finset.range p).image fun b : ℕ => (⟨1, b, 0, p⟩ : Mat)) ∪
      {(⟨p, 0, 0, 1⟩ : Mat)}) _ (fun N hN => by
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hN
    obtain ⟨hd, hr⟩ := hN
    have hr' : rawInf p N ≠ 0 := fun h => hr (by simp [h])
    obtain ⟨a, b, c, d⟩ := N
    unfold rawInf at hr'
    simp only at hr'
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_range, Finset.coe_singleton, Set.mem_union,
      Set.mem_image, Set.mem_Iio, Set.mem_singleton_iff, Mat.mk.injEq]
    split_ifs at hr' with h1 h2
    · obtain ⟨hc, ha, hdd, hb0, hb1⟩ := h1
      left; exact ⟨b.toNat, by omega, by omega, by omega, by omega, by omega⟩
    · obtain ⟨hc, ha, hdd, hb⟩ := h2
      right; exact ⟨ha, hb, hc, hdd⟩
    · exact absurd rfl hr')]
  rw [Finset.sum_union hdisj, Finset.sum_image hinj, Finset.sum_singleton]
  have h1 : ∀ b ∈ Finset.range p, (if (⟨1, b, 0, p⟩ : Mat).det = p then
      ((rawInf p ⟨1, b, 0, p⟩ : ℤ) : ℂ) * X ⟨1, b, 0, p⟩ else 0) = 12 * X ⟨1, b, 0, p⟩ := by
    intro b hb
    have hb' := Finset.mem_range.1 hb
    rw [if_pos (by simp [Mat.det]), rawInf, if_pos ⟨rfl, rfl, rfl, by simp, by simp; exact_mod_cast hb'⟩]
    norm_num
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, if_pos (by simp [Mat.det]), rawInf, if_neg (by
    rintro ⟨-, h, -⟩; simp at h; omega), if_pos ⟨rfl, rfl, rfl, rfl⟩]
  push_cast
  ring

theorem sum_Tinf {p : ℕ} (hp : p.Prime) (X : Mat → ℂ) (hX : ∀ N, X (-N) = X N) :
    ∑ᶠ N : Mat, (if N.det = p then ((Tinf p N : ℤ) : ℂ) * X N else 0) =
      24 * (∑ b ∈ Finset.range p, X ⟨1, b, 0, p⟩ + X ⟨p, 0, 0, 1⟩) := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hfin : ∀ f : Mat → ℤ, FinAt p f →
      (Function.support fun N : Mat => if N.det = p then ((f N : ℤ) : ℂ) * X N else 0).Finite := by
    intro f hf
    refine hf.subset fun N hN => ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hN
    exact ⟨hN.1, fun h => hN.2 (by simp [h])⟩
  have hr : FinAt p (rawInf p) := (finite_inBox p).subset fun N hN => inBox_rawInf hp2 hN.2
  have hr' : FinAt p (fun N => rawInf p (-N)) := finAt_comp hr (Equiv.neg Mat) (fun N => det_neg N)
  have e : ∀ N : Mat, (if N.det = p then ((Tinf p N : ℤ) : ℂ) * X N else 0) =
      (if N.det = p then ((rawInf p N : ℤ) : ℂ) * X N else 0) +
        (if N.det = p then ((rawInf p (-N) : ℤ) : ℂ) * X N else 0) := by
    intro N; split_ifs <;> simp [Tinf, sym, add_mul]
  rw [finsum_congr e, finsum_add_distrib (hfin _ hr) (hfin _ hr')]
  have e2 : (∑ᶠ N : Mat, if N.det = p then ((rawInf p (-N) : ℤ) : ℂ) * X N else 0) =
      ∑ᶠ N : Mat, if N.det = p then ((rawInf p N : ℤ) : ℂ) * X N else 0 := by
    rw [← finsum_comp_equiv (Equiv.neg Mat)]
    refine finsum_congr fun N => ?_
    simp only [Equiv.neg_apply, det_neg, neg_neg', hX]
  rw [e2, sum_rawInf hp]
  ring

/-! ## Property (A) on functions -/

/-- **Property (A) on `1`-periodic functions**, at a prime `p` and even `w`: for `z ∈ ℍ`,
`Σ_{det M = p} T̃(M) ((F − F|S)|M)(z) = 24 ((F|T^∞)(z) − ((F|T^∞)|S)(z))` (`T̃` times `24`). -/
theorem heckeA_fun (w : ℕ) (hw : Even w) {p : ℕ} (hp : p.Prime) {F : ℂ → ℂ} (hF : ∀ u, F (u + 1) = F u) {z : ℂ}
    (hz : 0 < z.im) :
    ∑ᶠ M : Mat, (if M.det = p then ((Tt M : ℤ) : ℂ) * (slashF w M F z - slashF w M (slashF w S F) z) else 0) =
      24 * (Gsum w p F z - z ^ w * Gsum w p F (-1 / z)) := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hp0 : (p : ℤ) ≠ 0 := by omega
  set Φ : Mat → ℂ := fun M => slashF w M F z with hΦ
  have hfin : ∀ f : Mat → ℤ, FinAt p f →
      (Function.support fun N : Mat => if N.det = p then ((f N : ℤ) : ℂ) * Φ N else 0).Finite := by
    intro f hf
    refine hf.subset fun N hN => ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hN
    exact ⟨hN.1, fun h => hN.2 (by simp [h])⟩
  -- the orbit principle
  have hη : FinAt p (zeta - tauP p) := finAt_sub (finAt_zeta (by omega)) (finAt_tauP hp2)
  have hprin := orbit_principle hp0 hη (by omega : (0 : ℤ) ≤ p)
    (fun M hM h => by
      by_cases h1 : zeta M = 0
      · exact inBox_tauP hp2 (by intro h2; apply h; simp [h1, h2])
      · exact bound_zeta (by omega) M hM h1)
    (fun M hM => os_eta hp hM) Φ (fun M => slashF_shiftT w M hF z)
  have hprin' : ∑ᶠ M : Mat, (if M.det = p then (((zeta - tauP p) M : ℤ) : ℂ) * Φ M else 0) = 0 := by
    refine Eq.trans (finsum_congr fun M => ?_) hprin
    split_ifs <;> simp [zsmul_eq_mul]
  have hz' : z.im ≠ 0 := hz.ne'
  -- split `ζ − T^∞(1 − S)`
  have e1 : ∀ M : Mat, (if M.det = p then (((zeta - tauP p) M : ℤ) : ℂ) * Φ M else 0) =
      ((if M.det = p then ((Tt M : ℤ) : ℂ) * Φ M else 0) - (if M.det = p then ((Tt (Si * M) : ℤ) : ℂ) * Φ M else 0)) -
      ((if M.det = p then ((Tinf p M : ℤ) : ℂ) * Φ M else 0) -
        (if M.det = p then ((Tinf p (M * Si) : ℤ) : ℂ) * Φ M else 0)) := by
    intro M; split_ifs <;> simp [zeta, tauP] <;> ring
  have hTt : FinAt p Tt := (finite_inBox p).subset fun M hM => bound_Tt (by omega) M hM.1 hM.2
  have hTtS : FinAt p (fun M => Tt (Si * M)) := finAt_left hTt S Si S_Si Si_S det_Si
  have hTi : FinAt p (Tinf p) := finAt_Tinf hp2
  have hTiS : FinAt p (fun M => Tinf p (M * Si)) := finAt_right hTi S Si S_Si Si_S det_Si
  rw [finsum_congr e1, finsum_sub_distrib ((hfin _ hTt).union (hfin _ hTtS) |>.subset
      (Function.support_sub _ _)) ((hfin _ hTi).union (hfin _ hTiS) |>.subset (Function.support_sub _ _)),
    finsum_sub_distrib (hfin _ hTt) (hfin _ hTtS), finsum_sub_distrib (hfin _ hTi) (hfin _ hTiS)] at hprin'
  -- reindex the `S`-terms
  have r1 : (∑ᶠ M : Mat, if M.det = p then ((Tt (Si * M) : ℤ) : ℂ) * Φ M else 0) =
      ∑ᶠ N : Mat, if N.det = p then ((Tt N : ℤ) : ℂ) * slashF w N (slashF w S F) z else 0 := by
    rw [← finsum_comp_equiv (leftEquiv S Si S_Si Si_S)]
    refine finsum_congr fun N => ?_
    simp only [leftEquiv, Equiv.coe_fn_mk, ← mul_assoc', Si_S, one_mul', det_mul, det_S, one_mul, hΦ]
    split_ifs with hN
    · rw [slashF_mul w (by rw [det_S]; norm_num) (by rw [hN]; exact hp0) F hz']
    · rfl
  have r2 : (∑ᶠ M : Mat, if M.det = p then ((Tinf p (M * Si) : ℤ) : ℂ) * Φ M else 0) =
      z ^ w * ∑ᶠ N : Mat, if N.det = p then ((Tinf p N : ℤ) : ℂ) * slashF w N F (-1 / z) else 0 := by
    rw [← finsum_comp_equiv (rightEquiv S Si S_Si Si_S), mul_finsum]
    refine finsum_congr fun N => ?_
    simp only [rightEquiv, Equiv.coe_fn_mk, mul_assoc', S_Si, mul_one', det_mul, det_S, mul_one, hΦ]
    split_ifs with hN
    · rw [← slashF_mul w (by rw [hN]; exact hp0) (by rw [det_S]; norm_num) F hz', slashF_S]; ring
    · simp
  rw [r1, r2, sum_Tinf hp _ (fun N => slashF_neg w hw N F z),
    sum_Tinf hp _ (fun N => slashF_neg w hw N F (-1 / z))] at hprin'
  have e2 : ∀ M : Mat, (if M.det = p then ((Tt M : ℤ) : ℂ) * (slashF w M F z - slashF w M (slashF w S F) z) else 0) =
      (if M.det = p then ((Tt M : ℤ) : ℂ) * Φ M else 0) -
        (if M.det = p then ((Tt M : ℤ) : ℂ) * slashF w M (slashF w S F) z else 0) := by
    intro M; split_ifs <;> simp [hΦ, mul_sub]
  have hfin2 : (Function.support fun N : Mat =>
      if N.det = p then ((Tt N : ℤ) : ℂ) * slashF w N (slashF w S F) z else 0).Finite := by
    refine hTt.subset fun N hN => ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hN
    exact ⟨hN.1, fun h => hN.2 (by simp [h])⟩
  rw [finsum_congr e2, finsum_sub_distrib (hfin _ hTt) hfin2]
  unfold Gsum
  linear_combination hprin'

/-! ## Property (A) on polynomials -/

theorem hk_eval (w : ℕ) {p : ℤ} {ξ : Mat → ℤ} (hξ : FinAt p ξ) (P : Polynomial.degreeLT ℂ (w + 1)) (z : ℂ) :
    ((hk w p ξ P : Polynomial.degreeLT ℂ (w + 1)) : ℂ[X]).eval z =
      ∑ᶠ M : Mat, if M.det = p then ((ξ M : ℤ) : ℂ) * (actL w (toC M) (P : ℂ[X])).eval z else 0 := by
  set L : (Polynomial.degreeLT ℂ (w + 1) →ₗ[ℂ] Polynomial.degreeLT ℂ (w + 1)) →ₗ[ℂ] ℂ :=
    Polynomial.leval z ∘ₗ (Polynomial.degreeLT ℂ (w + 1)).subtype ∘ₗ LinearMap.applyₗ P with hL
  have h := map_finsum L (hξ.subset (support_hk_subset w p ξ))
  have e : L (hk w p ξ) = ((hk w p ξ P : Polynomial.degreeLT ℂ (w + 1)) : ℂ[X]).eval z := rfl
  rw [← e, hk, h]
  refine finsum_congr fun M => ?_
  split_ifs
  · simp [hL]
  · simp

/-- **Property (A) on polynomials**: if `F` is `1`-periodic and `F − F|S = P` on `ℍ`, then
`(P|T̃)(z) = (F|T^∞)(z) − ((F|T^∞)|S)(z)` for `z ∈ ℍ` (`T̃` times `24`). -/
theorem heckeA_poly (w : ℕ) (hw : Even w) {p : ℕ} (hp : p.Prime) {F : ℂ → ℂ} (hF : ∀ u, F (u + 1) = F u)
    (P : Polynomial.degreeLT ℂ (w + 1)) (hFP : ∀ u : ℂ, 0 < u.im → F u - slashF w S F u = (P : ℂ[X]).eval u)
    {z : ℂ} (hz : 0 < z.im) :
    ((hk w p Tt P : Polynomial.degreeLT ℂ (w + 1)) : ℂ[X]).eval z =
      24 * (Gsum w p F z - z ^ w * Gsum w p F (-1 / z)) := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hTt : FinAt p Tt := (finite_inBox p).subset fun M hM => bound_Tt hp0 M hM.1 hM.2
  rw [hk_eval w hTt, ← heckeA_fun w hw hp hF hz]
  refine finsum_congr fun M => ?_
  split_ifs with hM
  · congr 1
    have hMp : 0 < M.det := by rw [hM]; exact hp0
    rw [← slashF_poly w M (natDegree_le_of_mem P.2) (den_ne_zero hMp.ne' hz.ne'),
      slashF_congr hMp (fun u hu => (hFP u hu).symm) hz w, slashF_sub]
  · rfl

/-! ## Polynomials are determined on `ℍ`; the Eisenstein period polynomial -/

theorem eq_of_eval_upper {P Q : ℂ[X]} (h : ∀ z : ℂ, 0 < z.im → P.eval z = Q.eval z) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinf : Set.Infinite (Set.range fun n : ℕ => ((n : ℂ) + 1) * Complex.I) := by
    refine Set.infinite_range_of_injective fun m n hmn => ?_
    have := congrArg Complex.im hmn
    simp at this
    exact_mod_cast this
  refine hinf.mono fun z hz => ?_
  obtain ⟨n, rfl⟩ := hz
  exact h _ (by simp; positivity)

/-- `1 − X^w ∈ V_w`, the period polynomial of the Eisenstein series. -/
def eisP (w : ℕ) : Polynomial.degreeLT ℂ (w + 1) :=
  ⟨1 - X ^ w, by
    rw [Polynomial.mem_degreeLT]
    refine (Polynomial.degree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [Polynomial.degree_one]; exact_mod_cast Nat.succ_pos w
    · rw [Polynomial.degree_X_pow]; exact_mod_cast Nat.lt_succ_self w⟩

theorem Gsum_one (w p : ℕ) (u : ℂ) : Gsum w p (fun _ => 1) u = (p : ℂ) ^ (w + 1) + 1 := by
  simp [Gsum, slashF, pow_succ]
  ring

/-- **The Eisenstein line is an eigenline**: `T̃_p (1 − X^w) = (1 + p^{w+1})(1 − X^w)` (times `24`), even `w`. -/
theorem hk_eisP (w : ℕ) (hw : Even w) {p : ℕ} (hp : p.Prime) :
    hk w p Tt (eisP w) = (24 * ((p : ℂ) ^ (w + 1) + 1)) • eisP w := by
  apply Subtype.ext
  apply eq_of_eval_upper
  intro z hz
  rw [heckeA_poly w hw hp (F := fun _ => 1) (fun _ => rfl) (eisP w) (fun u _ => by simp [eisP, slashF_S]) hz,
    Gsum_one, Gsum_one]
  simp [eisP]
  ring

end RH.EichlerSelberg
