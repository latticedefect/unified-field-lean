import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RCPhysical

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Filter R35.Spokes StatementsV3
noncomputable section
namespace R35.Block.Reflected

/-- Transport along equality of the side lengths. -/
private theorem avg_window_at {n h L : ℕ} [NeZero (n*h)] [NeZero L] (β : ℝ)
    (hL : L = n*h) (hn : 8 ≤ n) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a)
    (r s m : ℕ) (htest : AveragedTest 0 β n h (stepC (a^2/4^r)))
    (F G : C(LatticeConfig 2 L, ℝ))
    (hF : InTimes 0 (fun p => p < (s+1)*h) F)
    (hG : InTimes 0 (fun p => (s+2^r*m+1)*h ≤ p ∧ p < (n-(s+2^r*m))*h) G) :
    |wilsonExpectation 2 L β (fun U => F U * G U) -
      wilsonExpectation 2 L β F * wilsonExpectation 2 L β G| ≤
      Real.sqrt 2 * Real.exp (-(Real.log (1+a) * m)) * sigmaW β F * sigmaW β G := by
  subst L
  exact avg_window_cov 0 β hn hh ha r s m htest F G hF hG

theorem avg_gram_upper {n h M : ℕ} [NeZero M] [NeZero (n*h)] (β : ℝ)
    (hL : 2*M = n*h) (hn : 8 ≤ n) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a)
    (r s m : ℕ) (htest : AveragedTest 0 β n h (stepC (a^2/4^r)))
    (F : C(LatticeConfig 2 (2*M), ℝ))
    (hF : InTimes 0 (fun p => p < s*h) F)
    (hroom : 2*(m+1)*(2^r*h) + s*h + s*h ≤ (n-(s+2^r*(2*m)))*h) :
    |connected β F (2^r*h) m| ≤
      (Real.sqrt 2 * (sigmaW β F)^2) * ((1+a)⁻¹ ^ 2)^m := by
  let b := s*h
  let p := 2*(m+1)*(2^r*h)
  have hJ : InTimes 0 (fun z => z < (s+1)*h) (mirror b F) := by
    intro X Y he
    apply mirror_times hF X Y
    intro z u hu hz
    refine he z u ?_ hz
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hstep : (s+2^r*(2*m)+1)*h ≤ p+b := by
    have hx : 1 ≤ (2:ℕ)^r := Nat.succ_le_of_lt (by positivity)
    have hx' : 1*h ≤ 2*2^r*h := Nat.mul_le_mul_right _ (by omega)
    unfold p b
    nlinarith only [hx']
  have hG : InTimes 0 (fun u =>
      (s+2^r*(2*m)+1)*h ≤ u ∧ u < (n-(s+2^r*(2*m)))*h) (move (p+b) F) := by
    intro X Y he
    apply move_times (p+b) hF X Y
    intro z u hu hz
    exact he z u ⟨hstep.trans hu.1, hu.2.trans_le hroom⟩ hz
  have he := avg_window_at β hL hn hh ha r s (2*m) htest _ _ hJ hG
  rw [translated_cov, mirror_sigma, move_sigma, ← exp_rate ha] at he
  change |connected β F (2^r*h) m| ≤ _ at he
  refine he.trans_eq ?_
  rw [← pow_mul, inv_pow, div_eq_mul_inv]
  ring

/-- At fixed cutoff, take the volume upper limit separately for each
positive separation. The variance bound may depend arbitrarily on cutoff. -/
theorem avg_reflected_volume (M n : ℕ → ℕ) (h : ℕ)
    [∀ v, NeZero (M v)] [∀ v, NeZero (n v*h)]
    (β : ℝ) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a) (r s : ℕ)
    (F : ∀ v, C(LatticeConfig 2 (2*M v), ℝ))
    (hvol : Tendsto M atTop atTop)
    (hL : ∀ v, 2*M v = n v*h)
    (htest : ∀ᶠ v in atTop, AveragedTest 0 β (n v) h (stepC (a^2/4^r)))
    (hF : ∀ᶠ v in atTop, InTimes 0 (fun p => p < s*h) (F v))
    {C : ℝ} (hC : ∀ᶠ v in atTop, sigmaW β (F v) ≤ C) (m : ℕ) :
    0 ≤ limsup (fun v => connected β (F v) (2^r*h) m) atTop ∧
    limsup (fun v => connected β (F v) (2^r*h) m) atTop ≤
      ((1+a)⁻¹ ^ 2)^m * limsup (fun v => connected β (F v) (2^r*h) 0) atTop := by
  let W := 2^r*h
  let G := fun j v => connected β (F v) W j
  have hn : Tendsto n atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [hvol.eventually (eventually_ge_atTop (j*h))] with v hv
    exact Nat.le_of_mul_le_mul_right (by rw [← hL]; omega : j*h ≤ n v*h) (by omega)
  have hhalf (j : ℕ) : ∀ᶠ v in atTop,
      YMCentre.Reflection.SupportedOnPosHalf
        (timeShiftObs (((j+1)*W : ℕ) : ZMod (2*M v)) (F v)) := by
    filter_upwards [hF, hvol.eventually (eventually_ge_atTop ((j+1)*W + s*h))] with v hf hv
    exact move_positive hf _ hv
  refine profile_estimate G (C := Real.sqrt 2 * C^2) (by positivity) ?_ ?_ ?_ m
  · intro j
    filter_upwards [hhalf j] with v hv
    have he := multiPointConnGram_even_nonneg β (F v).continuous ((j+1)*W) hv
    rw [← Nat.mul_assoc] at he
    exact he
  · intro j
    let D := 2*(j+1)*W + s*h + s*h
    filter_upwards [htest, hF, hC, hn.eventually (eventually_ge_atTop
        (8+D+(s+2^r*(2*j))))] with v ht hf hc hv
    have hroom : D ≤ (n v-(s+2^r*(2*j)))*h :=
      (show D ≤ n v-(s+2^r*(2*j)) by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    have he := avg_gram_upper β (hL v) (by omega) hh ha r s j ht (F v) hf hroom
    exact (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2)
        (Real.sqrt_nonneg _)) (by positivity)))
  · intro j
    filter_upwards [hhalf j, hhalf (j+2)] with v hu hv
    have he := multiPointConnGram_threePoint_logConvex β (F v).continuous (j+1) W hu
      (by rw [show j+1+2 = j+2+1 by omega]; exact hv)
    rw [show j+1+2 = j+2+1 by omega] at he
    exact he

/-- First the volume limsup, then refinement. Only the first positive
separation must be bounded uniformly. No limit or common maximizing
subsequence is assumed. -/
theorem avg_reflected_refinement (M n : ℕ → ℕ → ℕ) (H r s : ℕ → ℕ)
    [∀ k v, NeZero (M k v)] [∀ k v, NeZero (n k v*H k)]
    (β : ℕ → ℝ) {δ : ℝ} (hd : 0 < δ)
    (F : ∀ k v, C(LatticeConfig 2 (2*M k v), ℝ))
    (hh : ∀ k, 2 ≤ H k) (hvol : ∀ k, Tendsto (M k) atTop atTop)
    (hL : ∀ k v, 2*M k v = n k v*H k)
    (ht : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      AveragedTest 0 (β k) (n k v) (H k) (stepC (δ/4^r k)))
    (hF : ∀ᶠ k in atTop, ∀ᶠ v in atTop, InTimes 0 (fun p => p < s k*H k) (F k v))
    (hC : ∀ᶠ k in atTop, ∃ C : ℝ, ∀ᶠ v in atTop, sigmaW (β k) (F k v) ≤ C)
    {B : ℝ} (hB : ∀ᶠ k in atTop,
      limsup (fun v => connected (β k) (F k v) (2^r k*H k) 0) atTop ≤ B) (m : ℕ) :
    let G := fun j k => limsup (fun v => connected (β k) (F k v) (2^r k*H k) j) atTop
    0 ≤ limsup (G m) atTop ∧
      limsup (G m) atTop ≤ ((1+Real.sqrt δ)⁻¹ ^ 2)^m * limsup (G 0) atTop := by
  intro G
  let q := (1+Real.sqrt δ)⁻¹ ^ 2
  have hratio (j : ℕ) : ∀ᶠ k in atTop, 0 ≤ G j k ∧ G j k ≤ q^j * G 0 k := by
    filter_upwards [ht, hF, hC] with k hk hf hc
    obtain ⟨C, hv⟩ := hc
    exact avg_reflected_volume (M k) (n k) (H k) (β k) (hh k) (Real.sqrt_pos.mpr hd)
      (r k) (s k) (F k) (hvol k) (hL k) (by rw [Real.sq_sqrt hd.le]; exact hk) hf hv j
  have hp (j : ℕ) : ∀ᶠ k in atTop, 0 ≤ G j k := (hratio j).mono fun _ h => h.1
  have hq : 0 ≤ q^m := by unfold q; positivity
  have hb : IsBoundedUnder (· ≤ ·) atTop (G 0) := ⟨B, eventually_map.mpr hB⟩
  have hu : IsBoundedUnder (· ≤ ·) atTop (fun k => q^m * G 0 k) :=
    ⟨q^m*B, eventually_map.mpr (hB.mono fun _ h => mul_le_mul_of_nonneg_left h hq)⟩
  have he : G m ≤ᶠ[atTop] (fun k => q^m * G 0 k) := (hratio m).mono fun _ h => h.2
  refine ⟨le_limsup_of_frequently_le (hp m).frequently ?_, ?_⟩
  · exact ⟨q^m*B, eventually_map.mpr (he.and hB |>.mono fun _ h => h.1.trans
      (mul_le_mul_of_nonneg_left h.2 hq))⟩
  · have hx := limsup_mul_le (u := fun _ : ℕ => q^m) (v := G 0)
      (Eventually.of_forall (fun _ => hq)).frequently
      ⟨q^m, eventually_map.mpr (Eventually.of_forall (fun _ => le_rfl))⟩ (hp 0) hb
    rw [limsup_const] at hx
    refine le_trans (limsup_le_limsup he ?_ hu) hx
    exact IsBoundedUnder.isCoboundedUnder_le ⟨0, eventually_map.mpr (hp m)⟩

end R35.Block.Reflected
