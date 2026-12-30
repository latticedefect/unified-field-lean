import Vendor.Whole.Dec30.SwapGrowth.SharpFlat
import Vendor.Whole.Dec30.SwapGrowth.SharpLaplace
import Vendor.Whole.Dec29.TwistedTorus.Growing

/-!
# The twisted box at weak coupling, from `β ≥ K m¹² (1 + log m)²`

Tom, 2026-12-30: "Widen the window: Push the proved boxes from β^(1/66) up towards β^(1/4), where gain can start".

* `fh_local2`: near the flat field the action is its quadratic part `q` up to `θ q + 1156 k |h|⁴/θ` for every `θ` in `(0, 1]`, `k` the number of squares: Cauchy–Schwarz over the faces, with the remainder of a face at most `34 |h|²`.
* `fh_tail`: the tail of the Gaussian of the box costs `8` for each free link.
* **`box_gauss`**, **`box_rate2`**, **`box_explicit2`**: for each `ε` one `K` serves every box with sides at most `m` and every `β ≥ K m¹² (1 + log m)²`. `RH.TwistedTorus.box_rate` has `K m³³`.

**Where `12` comes from.** The remainder on a typical field, of size `|h|² ≈ m² log m/β` (`coercive2`), is `β · θ⁻¹ · m⁴ |h|⁴` with `θ⁻¹ ≈ m⁴` the dimension: `m⁴ · m⁴ · m⁴ (log m)²/β`. Two of the three factors `m⁴` are the volume, the third is the
walk to the tree.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SwapGrowth

open Real StatementsV3 MeasureTheory Filter Topology RH.TransferOperator RH.OneBox RH.ToricCode RH.TwistedTorus
open scoped Quaternion

variable {t a l : ℕ} [NeZero t] [NeZero a] [NeZero l]

/-! ## The remainder, with a free share -/

theorem fh_local2 {w : QS (Fr t a l)} (hw : ‖w - 1‖ ≤ 1 / 2) (hr : 3 * ‖w - 1‖ ≤ r₁) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) :
    |fh w - qh (w - 1)| ≤ θ * qh (w - 1) + 1156 * Fintype.card (Kd t a l) * ‖w - 1‖ ^ 4 / θ := by
  have hF := FF_expand hw
  set ρ := ‖w - 1‖
  set L := LL t a l (w - 1) with hL
  have hk : ∀ k, |‖FF w k‖ ^ 2 - ‖L k‖ ^ 2| ≤ θ * ‖L k‖ ^ 2 + 2 * (1156 * ρ ^ 4 / θ) := fun k => by
    have a1 : ‖FF w k - L k‖ ≤ 34 * ρ ^ 2 := (norm_le_pi_norm (FF w - L) k).trans hF
    have a2 : |‖FF w k‖ - ‖L k‖| ≤ 34 * ρ ^ 2 := (abs_norm_sub_norm_le _ _).trans a1
    set x := ‖FF w k‖
    set y := ‖L k‖
    have hy : 0 ≤ y := norm_nonneg _
    set d := |x - y| with hd
    have hd0 : 0 ≤ d := abs_nonneg _
    have e : x ^ 2 - y ^ 2 = (x - y) * (2 * y) + (x - y) ^ 2 := by ring
    have a3 : |x ^ 2 - y ^ 2| ≤ d * (2 * y) + d ^ 2 := by
      rw [e]
      refine (abs_add_le _ _).trans (le_of_eq ?_)
      rw [abs_mul, abs_of_nonneg (show 0 ≤ 2 * y by positivity), abs_of_nonneg (sq_nonneg (x - y)), hd, sq_abs]
    have a4 : d ^ 2 ≤ 1156 * ρ ^ 4 := by have := pow_le_pow_left₀ hd0 a2 2; nlinarith
    have a5 : d * (2 * y) ≤ θ * y ^ 2 + d ^ 2 / θ := by
      rw [← sub_nonneg]
      have : θ * y ^ 2 + d ^ 2 / θ - d * (2 * y) = (θ * y - d) ^ 2 / θ := by field_simp; ring
      rw [this]; positivity
    have a6 : d ^ 2 / θ ≤ 1156 * ρ ^ 4 / θ := div_le_div_of_nonneg_right a4 h0.le
    have a7 : d ^ 2 ≤ d ^ 2 / θ := by rw [le_div_iff₀ h0]; exact mul_le_of_le_one_right (sq_nonneg d) h1
    linarith
  have hs := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hk k
  have e1 : fh w - qh (w - 1) = 1 / 2 * ∑ k, (‖FF w k‖ ^ 2 - ‖L k‖ ^ 2) := by
    rw [fh_sq hw hr, Finset.sum_sub_distrib]; unfold qh; ring
  have e2 : ∑ k : Kd t a l, (θ * ‖L k‖ ^ 2 + 2 * (1156 * ρ ^ 4 / θ)) = θ * ∑ k, ‖L k‖ ^ 2 + Fintype.card (Kd t a l) * (2 * (1156 * ρ ^ 4 / θ)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [e2] at hs
  rw [e1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h2 := (Finset.abs_sum_le_sum_abs _ _).trans hs
  have e3 : θ * qh (w - 1) = 1 / 2 * (θ * ∑ k, ‖L k‖ ^ 2) := by unfold qh; ring
  have e4 : 1156 * (Fintype.card (Kd t a l) : ℝ) * ρ ^ 4 / θ = 1 / 2 * (Fintype.card (Kd t a l) * (2 * (1156 * ρ ^ 4 / θ))) := by ring
  rw [e3, e4]
  linarith

/-! ## The linear functions that see the norm -/

theorem comp_add (v w : ℍ[ℝ]) (i : Fin 4) : TwistedTorus.comp (v + w) i = TwistedTorus.comp v i + TwistedTorus.comp w i := by fin_cases i <;> rfl
theorem comp_smul (s : ℝ) (v : ℍ[ℝ]) (i : Fin 4) : TwistedTorus.comp (s • v) i = s * TwistedTorus.comp v i := by fin_cases i <;> rfl

/-- One component of one link, with a sign. -/
def cmp (j : Fr t a l × Fin 4 × Bool) : QS (Fr t a l) →ₗ[ℝ] ℝ where
  toFun h := (if j.2.2 then 1 else -1) * TwistedTorus.comp (h j.1) j.2.1
  map_add' h h' := by rw [Pi.add_apply, comp_add, mul_add]
  map_smul' s h := by rw [Pi.smul_apply, comp_smul, RingHom.id_apply, smul_eq_mul]; ring

theorem cmp_apply (j : Fr t a l × Fin 4 × Bool) (h : QS (Fr t a l)) : cmp j h = (if j.2.2 then 1 else -1) * TwistedTorus.comp (h j.1) j.2.1 := rfl

theorem cmp_le (j : Fr t a l × Fin 4 × Bool) (h : QS (Fr t a l)) : cmp j h ≤ ‖h‖ := by
  have h1 : |TwistedTorus.comp (h j.1) j.2.1| ≤ ‖h j.1‖ := by
    refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [norm_sq_comp]
    exact Finset.single_le_sum (f := fun i => TwistedTorus.comp (h j.1) i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have h2 := h1.trans (norm_le_pi_norm h j.1)
  rw [cmp_apply]
  split_ifs
  · rw [one_mul]; exact (le_abs_self _).trans h2
  · rw [neg_one_mul]; exact (neg_le_abs _).trans h2

theorem cmp_sees (h : QS (Fr t a l)) : ∃ j, ‖h‖ ≤ 2 * cmp j h := by
  have hne : Nonempty (Fr t a l) := Fintype.card_pos_iff.1 (by rw [card_free]; omega)
  obtain ⟨e, he⟩ := Finite.exists_max fun e => ‖h e‖
  have h1 : ‖h‖ ≤ ‖h e‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 he
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => |TwistedTorus.comp (h e) i|
  have h2 : ‖h e‖ ≤ 2 * |TwistedTorus.comp (h e) i| := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [norm_sq_comp, mul_pow, sq_abs]
    refine (Finset.sum_le_card_nsmul _ _ (TwistedTorus.comp (h e) i ^ 2) fun j _ => ?_).trans (le_of_eq ?_)
    · rw [← sq_abs (TwistedTorus.comp (h e) j), ← sq_abs (TwistedTorus.comp (h e) i)]; exact pow_le_pow_left₀ (abs_nonneg _) (hi j) 2
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  rcases le_total 0 (TwistedTorus.comp (h e) i) with h3 | h3
  · refine ⟨(e, i, true), h1.trans (h2.trans (le_of_eq ?_))⟩
    rw [cmp_apply, abs_of_nonneg h3]; simp
  · refine ⟨(e, i, false), h1.trans (h2.trans (le_of_eq ?_))⟩
    rw [cmp_apply, abs_of_nonpos h3]; simp

open scoped Bg in
/-- **The tail of the Gaussian of the box**: `8` for each free link. -/
theorem fh_tail {c : ℝ} (hc : 0 < c) (hlow : ∀ w : QS (Fr t a l), c * ‖w - 1‖ ^ 2 ≤ fh w) {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 ≤ r) :
    ∫ h : QS (Fr t a l), {h : QS (Fr t a l) | r ≤ ‖h‖}.indicator (fun h => exp (-(s * qh h))) h ≤ 8 * Fintype.card (Fr t a l) * exp (-(s * c * r ^ 2 / 4)) * ∫ h : QS (Fr t a l), exp (-(s * qh h)) := by
  have h := gauss_tail (volume : Measure (QS (Fr t a l))) (qh_form hc hlow) (L := LL t a l) (fun _ => rfl) hc (qh_low hlow) cmp cmp_le cmp_sees hs hr
  refine h.trans (le_of_eq ?_)
  congr 2
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast; ring

/-! ## The Gaussian of the box, with one power of the side -/

lemma log_side {m : ℕ} (hm : (1 : ℝ) ≤ m) : 0 ≤ log m ∧ (1 : ℝ) ≤ 1 + log m := ⟨log_nonneg hm, by linarith [log_nonneg hm]⟩

set_option maxHeartbeats 1600000 in
open scoped Bg in
/-- **The box in the tree gauge is its Gaussian**, up to `ε`, from `β ≥ K m¹² (1 + log m)²`. -/
theorem box_gauss {ε c₃ : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) (hc₃ : 0 < c₃) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (t a l m : ℕ) [NeZero t] [NeZero a] [NeZero l], (∀ μ, side t a l μ ≤ m) →
    (∀ w : QS (Fr t a l), c₃ / m ^ 2 * ‖w - 1‖ ^ 2 ≤ fh w) → ∀ β, K * ((m : ℝ) ^ 12 * (1 + log m) ^ 2) ≤ β →
    (1 - 3 * ε) * Iq t a l ≤ (√β) ^ (4 * Fintype.card (Fr t a l)) * ∫ w : QS (Fr t a l), exp (-(β * fh w)) ∧
      (√β) ^ (4 * Fintype.card (Fr t a l)) * ∫ w : QS (Fr t a l), exp (-(β * fh w)) ≤ (1 + 6 * ε) * Iq t a l := by
  have hr₁ := r₁_pos
  set R₁ : ℝ := min (1 / 2) (r₁ / 3) with hR₁
  have hR₁0 : 0 < R₁ := lt_min (by norm_num) (by positivity)
  set X₁ : ℝ := 5 + |log (64 / ε)| with hX₁
  have hX1 : 5 ≤ X₁ := by rw [hX₁]; linarith [abs_nonneg (log (64 / ε))]
  set A : ℝ := 1344 / c₃ with hA
  have hA0 : 0 < A := by positivity
  set Y₁ : ℝ := 8 * (|log A| + 6) + |log ε| with hY₁
  have hY1 : 0 ≤ Y₁ := by positivity
  set V : ℝ := 2 * Y₁ + 16 * X₁ with hV
  have hV0 : 0 < V := by positivity
  set K₂ : ℝ := 24276 * 16 * 256 * X₁ ^ 2 / (c₃ ^ 2 * ε ^ 2) with hK₂
  set K₃ : ℝ := 65536 * 16 * 24276 / c₃ ^ 2 with hK₃
  set K₄ : ℝ := 2048 * 24276 * V / c₃ ^ 2 with hK₄
  set K₅ : ℝ := V / (c₃ * R₁ ^ 2) with hK₅
  have k2 : 0 ≤ K₂ := by positivity
  have k3 : 0 ≤ K₃ := by positivity
  have k4 : 0 ≤ K₄ := by positivity
  have k5 : 0 ≤ K₅ := by positivity
  refine ⟨1 + K₂ + K₃ + K₄ + K₅, by linarith, fun t a l m _ _ _ hm hlow β hβ => ?_⟩
  have hM := m_pos hm
  obtain ⟨hlog, hΛ1⟩ := log_side hM
  set M : ℝ := (m : ℝ) with hMd
  set Λ : ℝ := 1 + log M with hΛ
  have hP : ∀ n : ℕ, 1 ≤ M ^ n := fun n => one_le_pow₀ hM
  have hM0 : 0 < M := by linarith
  have hΛ0 : 0 < Λ := by linarith
  set G : ℝ := M ^ 12 * Λ ^ 2 with hG
  have hG1 : 1 ≤ G := one_le_mul_of_one_le_of_one_le (hP 12) (one_le_pow₀ hΛ1)
  have hG0 : 0 < G := by linarith
  have e0 : (1 + K₂ + K₃ + K₄ + K₅) * G = G + K₂ * G + K₃ * G + K₄ * G + K₅ * G := by ring
  rw [e0] at hβ
  have q2 := mul_nonneg k2 hG0.le
  have q3 := mul_nonneg k3 hG0.le
  have q4 := mul_nonneg k4 hG0.le
  have q5 := mul_nonneg k5 hG0.le
  have hβ0 : 0 < β := by linarith
  have b2 : K₂ * G ≤ β := by linarith
  have b3 : K₃ * G ≤ β := by linarith
  have b4 : K₄ * G ≤ β := by linarith
  have b5 : K₅ * G ≤ β := by linarith
  have hΛG : M ^ 12 * Λ ≤ G := by rw [hG]; have := le_mul_of_one_le_left hΛ0.le hΛ1; exact mul_le_mul_of_nonneg_left (by rw [sq]; exact this) (by positivity)
  set c : ℝ := c₃ / M ^ 2 with hcd
  have hc : 0 < c := by positivity
  -- the counts
  set N : ℝ := (Fintype.card (Fr t a l) : ℝ) with hN
  set k : ℝ := (Fintype.card (Kd t a l) : ℝ) with hk
  have hNM : N ≤ 4 * M ^ 4 := free_le hm
  have hkM : k ≤ 21 * M ^ 4 := Kd_le hm
  have hNcard : 1 ≤ Fintype.card (Fr t a l) := by rw [card_free]; omega
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast hNcard
  have hk0 : 0 < k := by
    have : Nonempty (Kd t a l) := ⟨Sum.inr (Sum.inl (0, 0, 0, 0))⟩
    rw [hk]; exact_mod_cast Fintype.card_pos
  have hfin : Module.finrank ℝ (QS (Fr t a l)) = 4 * Fintype.card (Fr t a l) := Bg.finrank_QS
  have hfin' : ((Module.finrank ℝ (QS (Fr t a l)) : ℕ) : ℝ) = 4 * N := by rw [hfin]; push_cast; rfl
  -- the two radii
  set x : ℝ := X₁ * Λ with hx
  have hx1 : 1 ≤ x := one_le_mul_of_one_le_of_one_le (by linarith) hΛ1
  set y : ℝ := Y₁ * M ^ 4 * Λ with hy
  have hy0 : 0 ≤ y := by positivity
  have hxy : 2 * y + 16 * x ≤ V * (M ^ 4 * Λ) := by
    have : X₁ * Λ ≤ X₁ * (M ^ 4 * Λ) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hΛ0.le (hP 4)) (by linarith)
    rw [hV, hx, hy]; nlinarith
  set r₀ : ℝ := √(16 * x / (β * c)) with hr₀
  set R : ℝ := √((2 * y + 16 * x) / (β * c)) with hR
  have hr2 : r₀ ^ 2 = 16 * x / (β * c) := sq_sqrt (by positivity)
  have hR2 : R ^ 2 = (2 * y + 16 * x) / (β * c) := sq_sqrt (by positivity)
  have hr0 : 0 < r₀ := sqrt_pos.2 (by positivity)
  have hrR : r₀ ≤ R := sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) (by positivity))
  have hR2' : R ^ 2 ≤ V * (M ^ 6 * Λ) / (β * c₃) := by
    rw [hR2]
    calc (2 * y + 16 * x) / (β * c) ≤ V * (M ^ 4 * Λ) / (β * c) := div_le_div_of_nonneg_right hxy (by positivity)
      _ = _ := by rw [hcd]; field_simp
  have hRR : R ≤ R₁ := by
    refine le_of_sq_le_sq ?_ hR₁0.le
    refine hR2'.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h6 : M ^ 6 * Λ ≤ G := le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hΛ0.le) hΛG
    have h7 : K₅ * (M ^ 6 * Λ) ≤ β := (mul_le_mul_of_nonneg_left h6 k5).trans b5
    calc V * (M ^ 6 * Λ) = K₅ * (M ^ 6 * Λ) * (c₃ * R₁ ^ 2) := by rw [hK₅]; field_simp
      _ ≤ β * (c₃ * R₁ ^ 2) := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = _ := by ring
  have hR₁a : R₁ ≤ 1 / 2 := min_le_left _ _
  have hR₁b : R₁ ≤ r₁ / 3 := min_le_right _ _
  have ex : β * c * r₀ ^ 2 / 16 = x := by rw [hr2]; field_simp
  -- the conditions of Laplace's method
  have c1 : 2 * (8 * N) * exp (-(β * c * r₀ ^ 2 / 16)) ≤ ε := by
    rw [ex]
    have h1 : log (64 / ε) + 4 * log M ≤ x := by
      have a1 := le_abs_self (log (64 / ε))
      have a2 : 0 ≤ |log (64 / ε)| * log M := mul_nonneg (abs_nonneg _) hlog
      rw [hx, hX₁, hΛ]; nlinarith
    have h2 : exp (-x) ≤ (64 / ε * M ^ 4)⁻¹ := by
      rw [exp_neg]
      refine inv_anti₀ (by positivity) ?_
      calc 64 / ε * M ^ 4 = exp (log (64 / ε) + 4 * log M) := by
            rw [exp_add, exp_log (by positivity), show 4 * log M = ((4 : ℕ) : ℝ) * log M by norm_num, exp_nat_mul, exp_log hM0]
        _ ≤ exp x := exp_le_exp.2 h1
    calc 2 * (8 * N) * exp (-x) ≤ 2 * (8 * (4 * M ^ 4)) * (64 / ε * M ^ 4)⁻¹ := by gcongr
      _ = ε := by field_simp; ring
  have c2 : β * (1156 * k) * r₀ ^ 4 * (4 * N) ≤ ε ^ 2 := by
    have e1 : r₀ ^ 4 = (16 * x / (β * c)) ^ 2 := by rw [← hr2]; ring
    rw [e1]
    calc β * (1156 * k) * (16 * x / (β * c)) ^ 2 * (4 * N) ≤ β * (1156 * (21 * M ^ 4)) * (16 * x / (β * c)) ^ 2 * (4 * (4 * M ^ 4)) := by gcongr
      _ = K₂ * G * ε ^ 2 / β := by rw [hcd, hx, hK₂, hG]; field_simp; ring
      _ ≤ ε ^ 2 := by rw [div_le_iff₀ hβ0, mul_comm (ε ^ 2)]; exact mul_le_mul_of_nonneg_right b2 (by positivity)
  have c3 : 65536 * (4 * N) * (1156 * k) ≤ β * c ^ 2 := by
    calc 65536 * (4 * N) * (1156 * k) ≤ 65536 * (4 * (4 * M ^ 4)) * (1156 * (21 * M ^ 4)) := by gcongr
      _ = K₃ * M ^ 12 * c ^ 2 := by rw [hcd, hK₃]; field_simp; ring
      _ ≤ β * c ^ 2 := by
          refine mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left ?_ k3) b3) (by positivity)
          exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hΛ1)
  have c4 : 2048 * (1156 * k) * R ^ 2 ≤ c := by
    calc 2048 * (1156 * k) * R ^ 2 ≤ 2048 * (1156 * (21 * M ^ 4)) * (V * (M ^ 6 * Λ) / (β * c₃)) := by gcongr
      _ = K₄ * (M ^ 12 * Λ) * c / β := by rw [hcd, hK₄]; field_simp; ring
      _ ≤ c := by
          rw [div_le_iff₀ hβ0, mul_comm c]
          exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hΛG k4).trans b4) hc.le
  have c5 : exp (-(β * c * R ^ 2 / 2)) * √(2 * (32 * k) / c) ^ (4 * Fintype.card (Fr t a l)) ≤ ε := by
    have h1 : y ≤ β * c * R ^ 2 / 2 := by
      have : β * c * R ^ 2 = 2 * y + 16 * x := by rw [hR2]; field_simp
      rw [this]; linarith
    have h2 : √(2 * (32 * k) / c) ^ (4 * Fintype.card (Fr t a l)) ≤ exp (8 * (|log A| + 6) * M ^ 4 * Λ) := by
      rw [show 4 * Fintype.card (Fr t a l) = 2 * (2 * Fintype.card (Fr t a l)) by ring, pow_mul, sq_sqrt (by positivity)]
      have a1 : 2 * (32 * k) / c ≤ exp ((|log A| + 6) * Λ) := by
        calc 2 * (32 * k) / c ≤ 2 * (32 * (21 * M ^ 4)) / c := by gcongr
          _ = A * M ^ 6 := by rw [hcd, hA]; field_simp; ring
          _ = exp (log A + 6 * log M) := by rw [exp_add, exp_log hA0, show 6 * log M = ((6 : ℕ) : ℝ) * log M by norm_num, exp_nat_mul, exp_log hM0]
          _ ≤ _ := by
              refine exp_le_exp.2 ?_
              have b1 := le_abs_self (log A)
              have b2 : 0 ≤ |log A| * log M := mul_nonneg (abs_nonneg _) hlog
              rw [hΛ]; nlinarith
      refine (pow_le_pow_left₀ (by positivity) a1 _).trans ?_
      rw [← exp_nat_mul, exp_le_exp]
      push_cast
      have b3 : 0 ≤ (|log A| + 6) * Λ := by positivity
      calc 2 * N * ((|log A| + 6) * Λ) ≤ 2 * (4 * M ^ 4) * ((|log A| + 6) * Λ) := by gcongr
        _ = _ := by ring
    calc _ ≤ exp (-y) * exp (8 * (|log A| + 6) * M ^ 4 * Λ) := mul_le_mul (exp_le_exp.2 (neg_le_neg h1)) h2 (by positivity) (exp_pos _).le
      _ = exp (-(|log ε| * (M ^ 4 * Λ))) := by rw [← exp_add]; congr 1; rw [hy, hY₁]; ring
      _ ≤ exp (log ε) := by
          refine exp_le_exp.2 ?_
          have a1 := neg_abs_le (log ε)
          have a2 : |log ε| ≤ |log ε| * (M ^ 4 * Λ) := le_mul_of_one_le_right (abs_nonneg _) (one_le_mul_of_one_le_of_one_le (hP 4) hΛ1)
          linarith
      _ = ε := exp_log hε0
  have hq := qh_form hc hlow
  have h := laplace_abs (volume : Measure (QS (Fr t a l))) (q := qh) (f := fh) (z := 1) (c := c) (C := 32 * k) (B := 1156 * k) (M := 8 * N) (r₀ := r₀) (R := R) (R₁ := R₁) (ε := ε) (β := β) hq hc
    (by positivity) (qh_low hlow) qh_up measurable_fh hlow (by positivity) (fun w hw θ h0 h1 => ?_) (by positivity) (fun s hs r hr => fh_tail hc hlow hs hr) (by rw [hfin]; omega) hε0 hε hβ0 hr0 hrR hRR
    (by rw [ex]; exact hx1) c1 (by rw [hfin']; exact c2) (by rw [hfin']; exact c3) c4 (by rw [hfin]; exact c5)
  · rwa [hfin] at h
  · exact fh_local2 (hw.le.trans hR₁a) (by linarith [hw.le.trans hR₁b]) h0 h1

/-! ## The twisted box -/

set_option maxHeartbeats 800000 in
/-- **The box at weak coupling with a rate**, from `β ≥ K m¹² (1 + log m)²`. -/
theorem box_rate2 {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 10) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (t a l m : ℕ) [NeZero t] [NeZero a] [NeZero l], (∀ μ, side t a l μ ≤ m) → ∃ Λ : ℝ, 0 < Λ ∧ ∀ β, K * ((m : ℝ) ^ 12 * (1 + log m) ^ 2) ≤ β →
    |wB β ^ Fintype.card (BX t a l) * Zb t a l β - Λ| ≤ 5 * ε * Λ ∧ wB β ^ Fintype.card (BX t a l) * Zb' t a l β ≤ ε * Λ := by
  have hn := n₀_pos
  obtain ⟨C, hC, hcoer⟩ := coercive2
  obtain ⟨s₀, β₁, hs₀, hβ₁, hav⟩ := holAve hε0
  obtain ⟨κ, hκ, hfar⟩ := twice_far
  set σ := min (s₀ / 76832) κ with hσd
  have hσ : 0 < σ := lt_min (by positivity) hκ
  obtain ⟨K₁, hK₁, hsm⟩ := small_far hσ hε0
  set c₃ := 1 / (4 + 2 * C) with hc₃d
  have hc₃ : 0 < c₃ := by positivity
  obtain ⟨K₂, hK₂, hgau⟩ := box_gauss (ε := ε / 2) (by positivity) (by linarith) hc₃
  refine ⟨K₁ + β₁ + K₂, by linarith, fun t a l m _ _ _ hm => ?_⟩
  have hM := m_pos hm
  obtain ⟨hlog, hΛ1⟩ := log_side hM
  set M : ℝ := (m : ℝ) with hMd
  have hP : ∀ n : ℕ, 1 ≤ M ^ n := fun n => one_le_pow₀ hM
  have hP0 : ∀ n : ℕ, 0 < M ^ n := fun n => by positivity
  set c := c₃ / M ^ 2 with hcd
  have hc : 0 < c := by positivity
  have hlow : ∀ w : QS (Fr t a l), c * ‖w - 1‖ ^ 2 ≤ fh w := fun w => by
    have h1 := fh_low (C := C / M ^ 2) (by positivity) (m := m) (fun u hu => (hcoer t a l m hm u hu).trans (le_of_eq (by rw [← hMd]; field_simp))) w
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) h1
    have e : 2 * (C / M ^ 2) * M ^ 4 = 2 * C * M ^ 2 := by field_simp
    rw [hcd, hc₃d, div_div, ← hMd, e]
    refine one_div_le_one_div_of_le (by positivity) ?_
    nlinarith [hP 2]
  have hI : 0 < Iq t a l := (qh_form hc hlow).integral_pos _
  refine ⟨4 * Iq t a l / n₀, by positivity, fun β hβ => ?_⟩
  set G : ℝ := M ^ 12 * (1 + log M) ^ 2 with hG
  have hG12 : M ^ 12 ≤ G := le_mul_of_one_le_right (hP0 12).le (one_le_pow₀ hΛ1)
  have hG1 : 1 ≤ G := (hP 12).trans hG12
  have hG0 : 0 < G := by linarith
  have e0 : (K₁ + β₁ + K₂) * G = K₁ * G + β₁ * G + K₂ * G := by ring
  rw [e0] at hβ
  have p1 : 0 ≤ K₁ * G := mul_nonneg (by linarith) hG0.le
  have p2 : β₁ ≤ β₁ * G := le_mul_of_one_le_right hβ₁.le hG1
  have p3 : 0 ≤ K₂ * G := mul_nonneg (by linarith) hG0.le
  have g1 : K₁ * M ^ 9 ≤ β := by
    have : K₁ * M ^ 9 ≤ K₁ * G := mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hM (by norm_num)).trans hG12) (by linarith)
    linarith
  have g2 : β₁ ≤ β := by linarith
  have g3 : K₂ * G ≤ β := by linarith
  have hβ0 : 0 < β := hβ₁.trans_le g2
  have hsmall := hsm t a l m hm c hc hlow β g1
  have hw0 : 0 < wB β ^ Fintype.card (BX t a l) := pow_pos (wB_pos hβ0) _
  constructor
  · have hav' : ∀ u : Lk (BX t a l), (bg t a l).act (cut u) < σ / M ^ 4 → |om β * M₁ β (hub (cut u)) - n₀| ≤ ε * n₀ := fun u hu => by
      refine hav β g2 _ ((hub_small (fun x μ h => cut_tree h) hm).trans_lt ?_)
      rw [lt_div_iff₀ (hP0 4)] at hu
      have : σ ≤ s₀ / 76832 := min_le_left _ _
      rw [le_div_iff₀ (by norm_num)] at this
      calc 76832 * M ^ 4 * (bg t a l).act (cut u) = 76832 * ((bg t a l).act (cut u) * M ^ 4) := by ring
        _ < 76832 * σ := mul_lt_mul_of_pos_left hu (by norm_num)
        _ ≤ s₀ := by linarith
    obtain ⟨j1, j2⟩ := hgau t a l m hm hlow β g3
    have hεI := mul_pos hε0 hI
    exact box_near hβ0 hε0.le hε hI hav' ⟨by linarith, by linarith⟩ hsmall
  · -- with a second unit of flux
    have h1 : Zb' t a l β ≤ exp (-(β * (σ / M ^ 4))) := by
      have hc' : Continuous fun u : Lk (BX t a l) => exp (-(β * act' u)) := by
        have : Continuous (act' : Lk (BX t a l) → ℝ) := by
          unfold act' Bg.face Bg.T
          refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => ?_
          exact (continuous_plaq 2).comp (by fun_prop)
        fun_prop
      have h := integral_mono (compact_integrable (m := lkHaar (BX t a l)) hc') (integrable_const (exp (-(β * (σ / M ^ 4))))) fun u => by
        refine exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hβ0.le))
        rw [div_le_iff₀ (hP0 4)]
        have := hfar t a l m hm u
        have : σ ≤ κ := min_le_right _ _
        linarith
      simpa [Zb'] using h
    have h2 : n₀ * (wB β ^ Fintype.card (BX t a l) * exp (-(β * (σ / M ^ 4)))) ≤ ε * Iq t a l := by
      refine le_trans ?_ hsmall
      have := om_pos hβ0
      have h3 : 0 < wB β ^ Fintype.card (BX t a l) * exp (-(β * (σ / M ^ 4))) := by positivity
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) h3.le
    calc wB β ^ Fintype.card (BX t a l) * Zb' t a l β ≤ wB β ^ Fintype.card (BX t a l) * exp (-(β * (σ / M ^ 4))) := mul_le_mul_of_nonneg_left h1 hw0.le
      _ ≤ ε * Iq t a l / n₀ := by rw [le_div_iff₀ hn]; linarith
      _ ≤ ε * (4 * Iq t a l / n₀) := by
          rw [mul_div_assoc']
          exact div_le_div_of_nonneg_right (by nlinarith [mul_pos hε0 hI]) hn.le

/-- **The twisted box is its weak-coupling limit**, up to `11ε`, from `β ≥ K m¹² (1 + log m)²`. The steps of `RH.TwistedTorus.box_explicit`. -/
theorem box_explicit2 {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 100) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (t a l m : ℕ) [NeZero t] [NeZero a] [NeZero l], (∀ μ, side t a l μ ≤ m) → ∀ β, K * ((m : ℝ) ^ 12 * (1 + log m) ^ 2) ≤ β →
    |wS β ^ Fintype.card (BX t a l) * Z0 l β t a - Lim t a l| ≤ 11 * ε * Lim t a l ∧ wS β ^ Fintype.card (BX t a l) * Z1 l β t a ≤ 2 * ε * Lim t a l := by
  obtain ⟨K, hK, h⟩ := box_rate2 hε0 (by linarith)
  refine ⟨K, hK, fun t a l m _ _ _ hm β hβ => ?_⟩
  obtain ⟨Λ, hΛ, h1⟩ := h t a l m hm
  have hL := Lim_pos (t := t) (a := a) (l := l)
  have h2 : |Lim t a l - Λ| ≤ 5 * ε * Λ := by
    have h3 : Tendsto (fun β => |wS β ^ Fintype.card (BX t a l) * Z0 l β t a - Λ|) atTop (𝓝 |Lim t a l - Λ|) := ((Z0_limit (t := t) (a := a) (l := l)).sub_const Λ).abs
    refine le_of_tendsto h3 ((eventually_ge_atTop (K * ((m : ℝ) ^ 12 * (1 + log m) ^ 2))).mono fun β hβ => ?_)
    rw [Z0_eq_Zb]; exact (h1 β hβ).1
  obtain ⟨h3, h4⟩ := h1 β hβ
  rw [Z0_eq_Zb, Z1_eq_Zb']
  have h5 := (abs_le.1 h2).1
  have h6 : Λ * (1 - 5 * ε) ≤ Lim t a l := by linarith
  have h7 : Λ ≤ 20 / 19 * Lim t a l := by nlinarith
  have h8 : ε * Λ ≤ ε * (20 / 19 * Lim t a l) := mul_le_mul_of_nonneg_left h7 hε0.le
  constructor
  · have h9 := abs_sub_le (wS β ^ Fintype.card (BX t a l) * Zb t a l β) Λ (Lim t a l)
    rw [abs_sub_comm Λ] at h9
    refine h9.trans ((add_le_add h3 h2).trans ?_)
    nlinarith [mul_pos hε0 hL]
  · refine h4.trans (h8.trans ?_)
    nlinarith [mul_pos hε0 hL]

end RH.SwapGrowth

end

#print axioms RH.SwapGrowth.fh_local2
#print axioms RH.SwapGrowth.fh_tail
#print axioms RH.SwapGrowth.box_gauss
#print axioms RH.SwapGrowth.box_rate2
#print axioms RH.SwapGrowth.box_explicit2
