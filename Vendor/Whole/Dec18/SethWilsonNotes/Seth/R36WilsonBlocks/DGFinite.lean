import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTLimit

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open StatementsV3
namespace R35.Block.Reflected

/-- After tilting, a first crossing of the barrier forces strict growth
up to the last index. Only the positive geometric weight is divided out. -/
private theorem tilted_endpoints (g : ℕ → ℝ) (ℓ : ℕ) {q B : ℝ} (hq : 0 < q)
    (hp : ∀ i ≤ ℓ, 0 ≤ g i)
    (hl : ∀ i, i+2 ≤ ℓ → g (i+1)^2 ≤ g i * g (i+2))
    (h₀ : g 0 ≤ B) (hℓ : g ℓ ≤ B*q^ℓ) (m : ℕ) (hm : m ≤ ℓ) :
    g m ≤ B*q^m := by
  let f := fun i : ℕ => g i / q^i
  have hn (i : ℕ) (hi : i ≤ ℓ) : 0 ≤ f i := div_nonneg (hp i hi) (pow_pos hq _).le
  have hc (i : ℕ) (hi : i+2 ≤ ℓ) : f (i+1)^2 ≤ f i * f (i+2) := by
    have he : (q^(i+1))^2 = q^i*q^(i+2) := by
      rw [← pow_mul, ← pow_add, show (i+1)*2 = i+(i+2) by omega]
    unfold f
    rw [div_pow, div_mul_div_comm, he]
    exact div_le_div_of_nonneg_right (hl i hi) (by positivity)
  have hstart : f 0 ≤ B := by simpa only [f, pow_zero, div_one] using h₀
  have hstep (i : ℕ) : i < ℓ → B < f i → f i < f (i+1) := by
    induction i with
    | zero => exact fun _ h => (hstart.not_gt h).elim
    | succ i ih =>
      intro hi h
      have hu : f i < f (i+1) := by
        rcases le_or_gt (f i) B with hle | hgt
        · exact hle.trans_lt h
        · exact ih (by omega) hgt
      have hn' := hn i (by omega)
      by_contra! hd
      have he := (hc i hi).trans (mul_le_mul_of_nonneg_left hd hn')
      rw [sq] at he
      exact (mul_lt_mul_of_pos_right hu (hn'.trans_lt hu)).not_ge he
  apply (div_le_iff₀ (pow_pos hq m)).mp
  change f m ≤ B
  by_contra! h
  have grow (k : ℕ) : m+k ≤ ℓ → B < f (m+k) := by
    induction k with
    | zero => exact fun _ => h
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      exact hprev.trans (hstep (m+k) (by omega) hprev)
  have hend : f ℓ ≤ B := (div_le_iff₀ (pow_pos hq ℓ)).mpr hℓ
  exact hend.not_gt (by simpa only [Nat.add_sub_of_le hm] using grow (ℓ-m) (by omega))

/-- One geometric endpoint estimate and the first positive separation
control every intermediate reflected Gram entry on the same finite torus. -/
theorem finite_envelope {n h M : ℕ} [NeZero M] [NeZero (n*h)] (β : ℝ)
    (hL : 2*M = n*h) (hn : 8 ≤ n) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a)
    (r s ℓ : ℕ) (htest : PinnedTest 0 β n h (stepC (a^2/4^r)))
    (F : C(LatticeConfig 2 (2*M), ℝ)) (hF : InTimes 0 (fun p => p < s*h) F)
    (hhalf : (ℓ+1)*(2^r*h)+s*h ≤ M)
    (hroom : 2*(ℓ+1)*(2^r*h)+s*h+s*h ≤ (n-(s+2^r*(2*ℓ)))*h)
    {q B : ℝ} (hq : 0 < q) (hb : connected β F (2^r*h) 0 ≤ B)
    (he : (Real.sqrt 2 * (sigmaW β F)^2) * ((1+a)⁻¹ ^ 2)^ℓ ≤ B*q^ℓ)
    (m : ℕ) (hm : m ≤ ℓ) :
    connected β F (2^r*h) m ≤ B*q^m := by
  let W := 2^r*h
  have hs (j : ℕ) (hj : j ≤ ℓ) : YMCentre.Reflection.SupportedOnPosHalf
      (timeShiftObs (((j+1)*W : ℕ) : ZMod (2*M)) F) := by
    apply move_positive hF
    exact (Nat.add_le_add (Nat.mul_le_mul_right W (Nat.succ_le_succ hj)) le_rfl).trans hhalf
  refine tilted_endpoints (connected β F W) ℓ hq ?_ ?_ hb
    ((le_abs_self _).trans ((gram_upper β hL hn hh ha r s ℓ htest F hF hroom).trans he)) m hm
  · intro j hj
    have h := multiPointConnGram_even_nonneg β F.continuous ((j+1)*W) (hs j hj)
    rw [← Nat.mul_assoc] at h
    exact h
  · intro j hj
    have h := multiPointConnGram_threePoint_logConvex β F.continuous (j+1) W
      (hs j (by omega)) (by rw [show j+1+2 = j+2+1 by omega]; exact hs (j+2) hj)
    rw [show j+1+2 = j+2+1 by omega] at h
    exact h

end R35.Block.Reflected
