import Vendor.Whole.Dec29.PatchWide.Spin
import Vendor.Whole.Dec25.PatchGap.QuatPlaq

/-!
# The correlations of two links of a plaquette, for `β ≤ 11/25`

Tom, 2026-12-29: "Raise 2/5".

The proofs of `RH.PatchGap.cor_held`, `cor_one`, `cor_two` with `near_cor` of `Spin.lean`, for `β ≤ 11/25` and fields of length at most `11/5`: two links of a plaquette have correlation at most `0.145`, `0.063`, `0.0314` with the other two held, one held and one averaged, both averaged.
At `β = 2/5` the old constants were `0.1395`, `0.0555`, `0.026`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchWide

open MeasureTheory Filter Topology StatementsV3 Function RH.PatchGap
open scoped InnerProductSpace Quaternion

-- an import makes the classical instances global; the slots are compared by the instance of `Fin`
attribute [-instance] Classical.decEq Classical.propDecidable
attribute [local instance 10000] instDecidableEqFin

/-! ## Averaging a link over its field -/

/-- `r a ≤ 93/200` for `r ≤ 11/10`: the mean of a link in a field of length `11/5`. -/
theorem mean_small {s a b c d r : ℝ} (h : Ratios s a b c d) (hr0 : 0 ≤ r) (hr : r ≤ 11 / 10) (hs : s = r ^ 2) : r * a ≤ 93 / 200 := by
  have h1 := mul_le_mul_of_nonneg_left h.a_le' hr0
  rw [hs] at h1
  have h2 : r * (6 + r ^ 2 / 2) ≤ 93 / 200 * (12 + 3 * r ^ 2) := by
    nlinarith [mul_nonneg hr0 hr0, mul_nonneg (sub_nonneg.2 hr) (sq_nonneg r), mul_nonneg (sub_nonneg.2 hr) hr0, sq_nonneg (r - 11 / 10)]
  have h3 : 0 < 12 + 3 * r ^ 2 := by positivity
  exact le_of_mul_le_mul_right (by nlinarith) h3

theorem bb_le {y c : ℝ} (hy : 0 ≤ y) (hy2 : y ≤ 11 / 5) (hc : 0 ≤ c) (hc2 : c ≤ 11 / 25) : bb y c ≤ 93 / 200 * c := by
  have h0 : (0 : ℝ) ≤ y ^ 2 / 4 := by positivity
  have h1 : rA ((y ^ 2 + c ^ 2) / 4) ≤ rA (y ^ 2 / 4) :=
    rA_antitone ⟨h0, by nlinarith⟩ ⟨by positivity, by nlinarith⟩ (by nlinarith [sq_nonneg c])
  have h2 := mean_small (ratios h0) (r := y / 2) (by positivity) (by linarith) (by ring)
  unfold bb
  calc _ ≤ rA (y ^ 2 / 4) * (c * y / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = c * (y / 2 * rA (y ^ 2 / 4)) := by ring
    _ ≤ c * (93 / 200) := mul_le_mul_of_nonneg_left h2 hc
    _ = _ := by ring

/-- **The average of a link over its field.** -/
theorem field_avg {F n m : ℍ[ℝ]} (hF : ‖F‖ ≤ 11 / 5) (hn : ‖n‖ = 1) (hFn : F = ‖F‖ • n) (hm : ‖m‖ = 1) {c : ℝ} (hc : 0 ≤ c) (hc2 : c ≤ 11 / 25) :
    CC ‖F‖ c * (1 - c ^ 2 * (121 / 2400)) * Real.exp (bb ‖F‖ c * ⟪n, m⟫_ℝ) ≤ ∫ g, Real.exp (⟪F, qu g⟫_ℝ + c * ⟪qu g, m⟫_ℝ) ∂(sunHaar 2) ∧
      ∫ g, Real.exp (⟪F, qu g⟫_ℝ + c * ⟪qu g, m⟫_ℝ) ∂(sunHaar 2) ≤ CC ‖F‖ c * Real.exp (bb ‖F‖ c * ⟪n, m⟫_ℝ) := by
  set y := ‖F‖ with hy
  have hy0 : 0 ≤ y := norm_nonneg F
  set t := ⟪n, m⟫_ℝ with ht
  have ht1 : |t| ≤ 1 := by have := abs_real_inner_le_norm n m; rwa [hn, hm, one_mul] at this
  have e1 : ∫ g, Real.exp (⟪F, qu g⟫_ℝ + c * ⟪qu g, m⟫_ℝ) ∂(sunHaar 2) = J 1 ((y ^ 2 + c ^ 2) / 4 + c * y / 2 * t) := by
    have e2 : ∀ g, ⟪F, qu g⟫_ℝ + c * ⟪qu g, m⟫_ℝ = ⟪F + c • m, qu g⟫_ℝ := fun g => by
      rw [inner_add_left, real_inner_smul_left, real_inner_comm m]
    simp only [e2]
    rw [spin_qu.mgf]
    congr 1
    have e3 : ⟪F, m⟫_ℝ = y * t := by conv_lhs => rw [hFn, real_inner_smul_left]
    rw [norm_add_sq_real, real_inner_smul_right, e3, norm_smul, hm, Real.norm_eq_abs, mul_one, sq_abs]; ring
  have hw : |c * y / 2 * t| ≤ 11 / 10 * c := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c * y / 2)]
    calc _ ≤ c * y / 2 * 1 := mul_le_mul_of_nonneg_left ht1 (by positivity)
      _ ≤ 11 / 10 * c := by nlinarith
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have hlow : 0 ≤ (y ^ 2 + c ^ 2) / 4 + c * y / 2 * t := by
    have : -(c * y / 2) ≤ c * y / 2 * t := by
      have := (abs_le.1 ht1).1
      nlinarith [(by positivity : 0 ≤ c * y / 2)]
    nlinarith [sq_nonneg (y - c)]
  have hs : (y ^ 2 + c ^ 2) / 4 ∈ Set.Icc (0 : ℝ) 3 := ⟨by positivity, by nlinarith⟩
  have hs' : (y ^ 2 + c ^ 2) / 4 + c * y / 2 * t ∈ Set.Icc (0 : ℝ) 3 := ⟨hlow, by nlinarith⟩
  have eb : bb y c * t = rA ((y ^ 2 + c ^ 2) / 4) * (c * y / 2 * t) := by unfold bb; ring
  rw [e1, eb]
  refine ⟨?_, J_le_exp hs hs'⟩
  refine le_trans ?_ (J_ge_exp hs.1 hlow)
  have h1 : (c * y / 2 * t) ^ 2 ≤ (11 / 10 * c) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
  unfold CC
  calc _ = J 1 ((y ^ 2 + c ^ 2) / 4) * Real.exp (rA ((y ^ 2 + c ^ 2) / 4) * (c * y / 2 * t)) * (1 - c ^ 2 * (121 / 2400)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [mul_pow (11 / 10 : ℝ) c 2]) (mul_pos (J_pos 1 hs.1) (Real.exp_pos _)).le

/-! ## Two links of the plaquette -/

/-- **The average over a link `l`** of the coupling `c` to the vector that the other three slots make. -/
theorem avg_slot {i j l : Fin 4} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) {Z : Fin 4 → ℍ[ℝ]} (hZ : ∀ k, k ≠ l → ‖Z k‖ = 1) {F n : ℍ[ℝ]}
    (hF : ‖F‖ ≤ 11 / 5) (hn : ‖n‖ = 1) (hFn : F = ‖F‖ • n) {c : ℝ} (hc : 0 ≤ c) (hc2 : c ≤ 11 / 25) {a b : ℍ[ℝ]} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    CC ‖F‖ c * (1 - c ^ 2 * (121 / 2400)) * Real.exp (bb ‖F‖ c * ⟪a, Mq i (update (update Z l n) j b)⟫_ℝ) ≤
        ∫ g, Real.exp (⟪F, qu g⟫_ℝ + c * Tq (update (update (update Z i a) j b) l (qu g))) ∂(sunHaar 2) ∧
      ∫ g, Real.exp (⟪F, qu g⟫_ℝ + c * Tq (update (update (update Z i a) j b) l (qu g))) ∂(sunHaar 2) ≤
        CC ‖F‖ c * Real.exp (bb ‖F‖ c * ⟪a, Mq i (update (update Z l n) j b)⟫_ℝ) := by
  have e1 : ∀ x : ℍ[ℝ], Tq (update (update (update Z i a) j b) l x) = ⟪x, Mq l (update (update Z i a) j b)⟫_ℝ := fun x => by
    rw [Tq_eq l, update_self, Mq_self]
  have e2 : ⟪n, Mq l (update (update Z i a) j b)⟫_ℝ = ⟪a, Mq i (update (update Z l n) j b)⟫_ℝ := by
    rw [← e1, ← Tq_two hij, update_comm hjl, update_comm hil]
  have hm : ‖Mq l (update (update Z i a) j b)‖ = 1 := by
    rw [norm_Mq hjl.symm (fun k h1 h2 => ?_), hb]
    by_cases h : k = i
    · subst h; simp [ha]
    · simp [h, hZ k h1]
  have h := field_avg hF hn hFn hm hc hc2
  rw [e2] at h
  simp only [e1]
  exact h

section cases

variable {β : ℝ} (hβ : 0 ≤ β) (hβ2 : β ≤ 11 / 25) {H : Fin 4 → ℍ[ℝ]} (hH : ∀ k, ‖H k‖ ≤ 11 / 5) (u : Fin 4 → SUN 2) {i j l m : Fin 4}
  (hij : i ≠ j) (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) (hlm : l ≠ m)

include hβ hβ2 hH hij hil him hjl hjm hlm

/-- **Both other links held.** -/
theorem cor_held : Cor2 (sunHaar 2) (fun p => w4 β H (two u i j p)) (145 / 1000) := by
  set Z : Fin 4 → ℍ[ℝ] := fun k => qu (u k) with hZdef
  have hZ : Unit2 i j Z := fun k _ _ => norm_qu _
  set C := Real.exp (⟪H l, Z l⟫_ℝ + ⟪H m, Z m⟫_ℝ) with hC
  have key : ∀ p, w4 β H (two u i j p) = C * twoW qu (fun y => Mq i (update Z j (qu y))) (H i) (Mq i (update Z j (H j))) β p := fun p => by
    rw [twoW_eq hij hZ, hC, ← Real.exp_add, w4, qu_two, Tq_two hij, sum_four i j l m hij hil him hjl hjm hlm,
      Finset.sum_insert (by simp [hij, hil, him]), Finset.sum_insert (by simp [hjl, hjm]), Finset.sum_insert (by simp [hlm]), Finset.sum_singleton]
    unfold two
    simp only [update_self, update_of_ne hij, update_of_ne hil.symm, update_of_ne hjl.symm, update_of_ne him.symm, update_of_ne hjm.symm]
    congr 1; ring
  refine near_cor spin_qu (spin_Mq hij hZ) (hH i) (by rw [norm_Mq hij hZ]; exact hH j) hβ hβ2 ((continuous_w4 β H).comp (continuous_two u))
    (Real.exp_pos _) le_rfl zero_lt_one (fun p => ?_) (fun p => (key p).le) ?_
  · rw [sub_zero, mul_one]; exact (key p).ge
  · have := kap2_mono hβ hβ2
    have h2 : kap2 (11 / 25) ≤ 145 / 1000 := by unfold kap2; norm_num
    linarith

/-- **One link held, one averaged.** -/
theorem cor_one : Cor2 (sunHaar 2) (fun p => ∫ g, w4 β H (update (two u i j p) l g) ∂(sunHaar 2)) (63 / 1000) := by
  obtain ⟨n, hn, hFn⟩ := unit_dir (H l)
  set Z : Fin 4 → ℍ[ℝ] := fun k => qu (u k) with hZdef
  have hZ1 : ∀ k, ‖Z k‖ = 1 := fun k => norm_qu _
  set Z' := update Z l n with hZ'
  have hZ : Unit2 i j Z' := fun k _ _ => by
    by_cases h : k = l
    · subst h; simp [hZ', hn]
    · simp [hZ', h, hZ1]
  set C := Real.exp ⟪H m, Z m⟫_ℝ with hC
  have hC0 : 0 < C := Real.exp_pos _
  have hy := norm_nonneg (H l)
  set b := bb ‖H l‖ β with hb
  have hb0 : 0 ≤ b := bb_nonneg hy hβ
  have hb1 : b ≤ 93 / 200 * β := bb_le hy (hH l) hβ hβ2
  have key : ∀ p, ∫ g, w4 β H (update (two u i j p) l g) ∂(sunHaar 2) = C * Real.exp (⟪H i, qu p.1⟫_ℝ + ⟪H j, qu p.2⟫_ℝ) *
      ∫ g, Real.exp (⟪H l, qu g⟫_ℝ + β * Tq (update (update (update Z i (qu p.1)) j (qu p.2)) l (qu g))) ∂(sunHaar 2) := fun p => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only
    rw [hC, ← Real.exp_add, ← Real.exp_add, w4, qu_update, qu_two, sum_four i j l m hij hil him hjl hjm hlm,
      Finset.sum_insert (by simp [hij, hil, him]), Finset.sum_insert (by simp [hjl, hjm]), Finset.sum_insert (by simp [hlm]), Finset.sum_singleton]
    unfold two
    simp only [update_self, update_of_ne hij, update_of_ne hil, update_of_ne hjl, update_of_ne hlm.symm, update_of_ne him.symm, update_of_ne hjm.symm]
    congr 1; ring
  have hav := fun p : SUN 2 × SUN 2 => avg_slot hij hil hjl (Z := Z) (fun k _ => hZ1 k) (hH l) hn hFn hβ hβ2 (norm_qu p.1) (norm_qu p.2)
  have hCC := CC_pos ‖H l‖ β
  have cR : Continuous fun p => ∫ g, w4 β H (update (two u i j p) l g) ∂(sunHaar 2) :=
    (RH.SpectralWeight.cont_integral_update (sunHaar 2) l (continuous_w4 β H)).comp (continuous_two u)
  have hβsq : β ^ 2 ≤ 121 / 625 := by nlinarith
  refine near_cor spin_qu (spin_Mq hij hZ) (h := H i) (k := Mq i (update Z' j (H j))) (b := b) (θ := β ^ 2 * (121 / 2400)) (C := C * CC ‖H l‖ β) (hH i)
    (by rw [norm_Mq hij hZ]; exact hH j) hb0 (by linarith) cR (mul_pos hC0 hCC) (by positivity) (by linarith) (fun p => ?_) (fun p => ?_) ?_
  · rw [key p, twoW_eq hij hZ, Real.exp_add (_ + _)]
    have := mul_le_mul_of_nonneg_left (hav p).1 (mul_pos hC0 (Real.exp_pos (⟪H i, qu p.1⟫_ℝ + ⟪H j, qu p.2⟫_ℝ))).le
    linarith
  · rw [key p, twoW_eq hij hZ, Real.exp_add (_ + _)]
    have := mul_le_mul_of_nonneg_left (hav p).2 (mul_pos hC0 (Real.exp_pos (⟪H i, qu p.1⟫_ℝ + ⟪H j, qu p.2⟫_ℝ))).le
    linarith
  · have h1 := kap2_mono hb0 (by linarith : b ≤ 1023 / 5000)
    have h2 : kap2 (1023 / 5000) ≤ 574 / 10000 := by unfold kap2; norm_num
    linarith

/-- **Both other links averaged.** -/
theorem cor_two : Cor2 (sunHaar 2) (fun p => ∫ g, ∫ g', w4 β H (update (update (two u i j p) l g) m g') ∂(sunHaar 2) ∂(sunHaar 2)) (314 / 10000) := by
  obtain ⟨n, hn, hFn⟩ := unit_dir (H l)
  obtain ⟨n', hn', hFn'⟩ := unit_dir (H m)
  set Z : Fin 4 → ℍ[ℝ] := fun k => qu (u k) with hZdef
  have hZ1 : ∀ k, ‖Z k‖ = 1 := fun k => norm_qu _
  set Zm := update Z m n' with hZm
  have hZm1 : ∀ k, ‖Zm k‖ = 1 := fun k => by
    by_cases h : k = m
    · subst h; simp [hZm, hn']
    · simp [hZm, h, hZ1]
  set Z' := update Zm l n with hZ'
  have hZ : Unit2 i j Z' := fun k _ _ => by
    by_cases h : k = l
    · subst h; simp [hZ', hn]
    · simp [hZ', h, hZm1]
  have hy := norm_nonneg (H l)
  have hy' := norm_nonneg (H m)
  set b₁ := bb ‖H m‖ β with hb₁
  have b10 : 0 ≤ b₁ := bb_nonneg hy' hβ
  have b11 : b₁ ≤ 93 / 200 * β := bb_le hy' (hH m) hβ hβ2
  set b := bb ‖H l‖ b₁ with hb
  have hb0 : 0 ≤ b := bb_nonneg hy b10
  have hb1 : b ≤ 93 / 200 * b₁ := bb_le hy (hH l) b10 (by linarith)
  have hC1 := CC_pos ‖H m‖ β
  have hC2 := CC_pos ‖H l‖ b₁
  have hβsq : β ^ 2 ≤ 121 / 625 := by nlinarith
  have hbsq : b₁ ^ 2 ≤ 419 / 10000 := by nlinarith
  -- the inner average
  have key : ∀ (p : SUN 2 × SUN 2) (g : SUN 2), ∫ g', w4 β H (update (update (two u i j p) l g) m g') ∂(sunHaar 2) = Real.exp (⟪H i, qu p.1⟫_ℝ + ⟪H j, qu p.2⟫_ℝ + ⟪H l, qu g⟫_ℝ) *
      ∫ g', Real.exp (⟪H m, qu g'⟫_ℝ + β * Tq (update (update (update (update Z i (qu p.1)) j (qu p.2)) l (qu g)) m (qu g'))) ∂(sunHaar 2) := fun p g => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun g' => ?_)
    simp only
    rw [← Real.exp_add, w4, qu_update, qu_update, qu_two, sum_four i j l m hij hil him hjl hjm hlm,
      Finset.sum_insert (by simp [hij, hil, him]), Finset.sum_insert (by simp [hjl, hjm]), Finset.sum_insert (by simp [hlm]), Finset.sum_singleton]
    unfold two
    simp only [update_self, update_of_ne hij, update_of_ne hil, update_of_ne hjl, update_of_ne hlm, update_of_ne him, update_of_ne hjm]
    congr 1; ring
  have hin : ∀ (p : SUN 2 × SUN 2) (g : SUN 2), CC ‖H m‖ β * (1 - β ^ 2 * (121 / 2400)) * Real.exp (b₁ * Tq (update (update (update Zm i (qu p.1)) j (qu p.2)) l (qu g))) ≤
        ∫ g', Real.exp (⟪H m, qu g'⟫_ℝ + β * Tq (update (update (update (update Z i (qu p.1)) j (qu p.2)) l (qu g)) m (qu g'))) ∂(sunHaar 2) ∧
      ∫ g', Real.exp (⟪H m, qu g'⟫_ℝ + β * Tq (update (update (update (update Z i (qu p.1)) j (qu p.2)) l (qu g)) m (qu g'))) ∂(sunHaar 2) ≤
        CC ‖H m‖ β * Real.exp (b₁ * Tq (update (update (update Zm i (qu p.1)) j (qu p.2)) l (qu g))) := fun p g => by
    have h := avg_slot hjl hjm hlm (Z := update Z i (qu p.1)) (fun k _ => by
      by_cases h : k = i
      · subst h; simp [norm_qu]
      · simp [h, hZ1]) (hH m) hn' hFn' hβ hβ2 (norm_qu p.2) (norm_qu g)
    rw [← Tq_two hjl, update_comm him, ← hZm] at h
    exact h
  have hout := fun p : SUN 2 × SUN 2 => avg_slot hij hil hjl (Z := Zm) (fun k _ => hZm1 k) (hH l) hn hFn b10 (by linarith) (norm_qu p.1) (norm_qu p.2)
  have cin : Continuous fun z : Fin 4 → SUN 2 => ∫ g', w4 β H (update z m g') ∂(sunHaar 2) :=
    RH.SpectralWeight.cont_integral_update (sunHaar 2) m (continuous_w4 β H)
  have cR : Continuous fun p => ∫ g, ∫ g', w4 β H (update (update (two u i j p) l g) m g') ∂(sunHaar 2) ∂(sunHaar 2) :=
    (RH.SpectralWeight.cont_integral_update (sunHaar 2) l cin).comp (continuous_two u)
  have cq := fun p : SUN 2 × SUN 2 => fun x : Fin 4 => continuous_Mq x l (update (update Zm i (qu p.1)) j (qu p.2)) continuous_qu
  have cT : ∀ p : SUN 2 × SUN 2, Continuous fun g => Tq (update (update (update Zm i (qu p.1)) j (qu p.2)) l (qu g)) := fun p => by
    have e : ∀ g, Tq (update (update (update Zm i (qu p.1)) j (qu p.2)) l (qu g)) = ⟪qu g, Mq l (update (update Zm i (qu p.1)) j (qu p.2))⟫_ℝ := fun g => by
      rw [Tq_eq l, update_self, Mq_self]
    simp only [e]
    exact continuous_qu.inner continuous_const
  have cq1 := continuous_qu
  have iL : ∀ p, Integrable (fun g => ∫ g', w4 β H (update (update (two u i j p) l g) m g') ∂(sunHaar 2)) (sunHaar 2) := fun p =>
    RH.SpectralWeight.integrable_cont _ (cin.comp (RH.SpectralWeight.cont_update l _))
  have iR : ∀ p : SUN 2 × SUN 2, ∀ c : ℝ, Integrable (fun g => c * Real.exp (⟪H l, qu g⟫_ℝ + b₁ * Tq (update (update (update Zm i (qu p.1)) j (qu p.2)) l (qu g))))
      (sunHaar 2) := fun p c => RH.SpectralWeight.integrable_cont _ (by have := cT p; fun_prop)
  have hθ1 : (0 : ℝ) ≤ 1 - β ^ 2 * (121 / 2400) := by linarith
  refine near_cor spin_qu (spin_Mq hij hZ) (h := H i) (k := Mq i (update Z' j (H j))) (b := b) (θ := β ^ 2 * (121 / 2400) + b₁ ^ 2 * (121 / 2400))
    (C := CC ‖H m‖ β * CC ‖H l‖ b₁) (hH i) (by rw [norm_Mq hij hZ]; exact hH j) hb0 (by linarith) cR (mul_pos hC1 hC2) (by positivity) (by linarith)
    (fun p => ?_) (fun p => ?_) ?_
  · rw [twoW_eq hij hZ, Real.exp_add (_ + _)]
    set e₀ := Real.exp (⟪H i, qu p.1⟫_ℝ + ⟪H j, qu p.2⟫_ℝ) with he₀
    have he0 : 0 < e₀ := Real.exp_pos _
    set t := Real.exp (b * ⟪qu p.1, Mq i (update Z' j (qu p.2))⟫_ℝ) with ht
    have ht0 : 0 < t := Real.exp_pos _
    calc _ ≤ e₀ * (CC ‖H m‖ β * (1 - β ^ 2 * (121 / 2400))) * (CC ‖H l‖ b₁ * (1 - b₁ ^ 2 * (121 / 2400)) * t) := by
          have h1 : 1 - (β ^ 2 * (121 / 2400) + b₁ ^ 2 * (121 / 2400)) ≤ (1 - β ^ 2 * (121 / 2400)) * (1 - b₁ ^ 2 * (121 / 2400)) := by nlinarith [mul_nonneg (sq_nonneg β) (sq_nonneg b₁)]
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ CC ‖H m‖ β * CC ‖H l‖ b₁ * (e₀ * t))
          linarith
      _ ≤ e₀ * (CC ‖H m‖ β * (1 - β ^ 2 * (121 / 2400))) * ∫ g, Real.exp (⟪H l, qu g⟫_ℝ + b₁ * Tq (update (update (update Zm i (qu p.1)) j (qu p.2)) l (qu g)))
            ∂(sunHaar 2) := mul_le_mul_of_nonneg_left (hout p).1 (by positivity)
      _ ≤ _ := by
          rw [← integral_const_mul]
          refine integral_mono (iR p _) (iL p) fun g => ?_
          simp only
          rw [key, Real.exp_add (_ + _), ← he₀, Real.exp_add]
          have := mul_le_mul_of_nonneg_left (hin p g).1 (mul_pos he0 (Real.exp_pos ⟪H l, qu g⟫_ℝ)).le
          linarith
  · rw [twoW_eq hij hZ, Real.exp_add (_ + _)]
    set e₀ := Real.exp (⟪H i, qu p.1⟫_ℝ + ⟪H j, qu p.2⟫_ℝ) with he₀
    have he0 : 0 < e₀ := Real.exp_pos _
    calc _ ≤ e₀ * CC ‖H m‖ β * ∫ g, Real.exp (⟪H l, qu g⟫_ℝ + b₁ * Tq (update (update (update Zm i (qu p.1)) j (qu p.2)) l (qu g))) ∂(sunHaar 2) := by
          rw [← integral_const_mul]
          refine integral_mono (iL p) (iR p _) fun g => ?_
          simp only
          rw [key, Real.exp_add (_ + _), ← he₀, Real.exp_add]
          have := mul_le_mul_of_nonneg_left (hin p g).2 (mul_pos he0 (Real.exp_pos ⟪H l, qu g⟫_ℝ)).le
          linarith
      _ ≤ e₀ * CC ‖H m‖ β * (CC ‖H l‖ b₁ * Real.exp (b * ⟪qu p.1, Mq i (update Z' j (qu p.2))⟫_ℝ)) := mul_le_mul_of_nonneg_left (hout p).2 (by positivity)
      _ = _ := by ring
  · have h1 := kap2_mono hb0 (by linarith : b ≤ 952 / 10000)
    have h2 : kap2 (952 / 10000) ≤ 2503 / 100000 := by unfold kap2; norm_num
    linarith

end cases

end RH.PatchWide

end

#print axioms RH.PatchWide.field_avg
#print axioms RH.PatchWide.cor_held
#print axioms RH.PatchWide.cor_one
#print axioms RH.PatchWide.cor_two
