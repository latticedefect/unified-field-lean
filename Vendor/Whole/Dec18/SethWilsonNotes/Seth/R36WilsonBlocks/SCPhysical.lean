import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.SCMerge
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTLimit

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter StatementsV3 R35.Spokes
noncomputable section
namespace R35.Block

private theorem small_step {n h : ℕ} [NeZero (n*h)] {β : ℝ} (hh : 2 ≤ h)
    (hb : |β| ≤ 1/32768) : PinnedTest 0 β n h (stepC ((2/15)/4^(0 : ℕ))) := by
  rw [show stepC ((2/15)/4^(0 : ℕ)) = 15/34 by norm_num [stepC]]
  exact small_pinned 0 β hh hb

private theorem small_volume_eq (N N' : ℕ → ℕ → ℕ)
    [∀ k v, NeZero (N k v)] [∀ k v, NeZero (N' k v)]
    (b : ℕ → ℝ) (p : ℕ → ℕ) (he : N = N') :
    volumeFirst N b p = volumeFirst N' b p := by
  subst N'
  rfl

/-- The spacing is τ/(4H). Each fixed row separation is estimated after
taking the volume upper limit and then refining the spacing. -/
theorem small_decay_physical (b : ℕ → ℝ) (H : ℕ → ℕ) [∀ k, NeZero (H k)]
    {τ : ℝ} (hτ : 0 < τ) (hh : ∀ k, 2 ≤ H k) (href : Tendsto H atTop atTop)
    (hb : ∀ᶠ k in atTop, |b k| ≤ 1/32768) :
    let a := fun k => τ / ((4 * H k : ℕ) : ℝ)
    let rate := 4 * Real.log (1 + Real.sqrt (2/15)) / τ
    0 < rate ∧ Tendsto a atTop (nhds 0) ∧
    (∀ k, Tendsto (fun v : ℕ => a k * (((v+8)*H k : ℕ) : ℝ)) atTop atTop) ∧
    ∀ m : ℕ, (∀ k, a k * (((m+1)*H k : ℕ) : ℝ) = (m+1 : ℝ)*τ/4) ∧
      volumeFirst (fun k v => (v+8)*H k) b (fun k => (m+1)*H k) ≤
        Real.sqrt 2 * (1 + Real.sqrt (2/15)) * Real.exp (-(rate * ((m+1 : ℝ)*τ/4))) := by
  have ht : ∀ᶠ k in atTop, ∀ᶠ v : ℕ in atTop,
      PinnedTest 0 (b k) (2^(0 : ℕ)*(v+8)) (H k) (stepC ((2/15)/4^(0 : ℕ))) :=
    hb.mono fun k hk => Eventually.of_forall fun _ => small_step (hh k) hk
  have he := decay_physical b (fun _ => 0) H (δ := 2/15) (by norm_num) hτ hh
    (by simpa only [pow_zero, one_mul] using href) ht
  intro a rate
  obtain ⟨hr, ha, hv, hm⟩ := he
  refine ⟨hr, ?_, ?_, ?_⟩
  · simpa only [a, pow_zero, one_mul] using ha
  · simpa only [a, pow_zero, one_mul] using hv
  · intro m
    obtain ⟨hp, hu⟩ := hm m
    rw [small_volume_eq (fun k v => 2^(0 : ℕ)*(v+8)*H k)
      (fun k v => (v+8)*H k) b _ (by funext k v; simp)] at hu
    simpa only [a, rate, pow_zero, one_mul] using And.intro hp hu

namespace Reflected

/-- The standard deviation bound may depend on cutoff. The first positive
separation has a uniform upper bound on its volume limsup. -/
theorem small_reflected_refinement (M n : ℕ → ℕ → ℕ) (H s : ℕ → ℕ)
    [∀ k v, NeZero (M k v)] [∀ k v, NeZero (n k v*H k)]
    (β : ℕ → ℝ) (hb : ∀ᶠ k in atTop, |β k| ≤ 1/32768)
    (F : ∀ k v, C(LatticeConfig 2 (2*M k v), ℝ))
    (hh : ∀ k, 2 ≤ H k) (hvol : ∀ k, Tendsto (M k) atTop atTop)
    (hL : ∀ k v, 2*M k v = n k v*H k)
    (hF : ∀ᶠ k in atTop, ∀ᶠ v in atTop, InTimes 0 (fun p => p < s k*H k) (F k v))
    (hC : ∀ᶠ k in atTop, ∃ C : ℝ, ∀ᶠ v in atTop, sigmaW (β k) (F k v) ≤ C)
    {B : ℝ} (hB : ∀ᶠ k in atTop,
      limsup (fun v => connected (β k) (F k v) (H k) 0) atTop ≤ B) (m : ℕ) :
    let G := fun j k => limsup (fun v => connected (β k) (F k v) (H k) j) atTop
    0 ≤ limsup (G m) atTop ∧
      limsup (G m) atTop ≤ ((1+Real.sqrt (2/15))⁻¹ ^ 2)^m * limsup (G 0) atTop := by
  have ht : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      PinnedTest 0 (β k) (n k v) (H k) (stepC ((2/15)/4^(0 : ℕ))) :=
    hb.mono fun k hk => Eventually.of_forall fun _ => small_step (hh k) hk
  simpa only [pow_zero, one_mul] using
    reflected_refinement M n H (fun _ => 0) s β (δ := 2/15) (by norm_num) F hh hvol hL ht hF hC
      (B := B) (by simpa only [pow_zero, one_mul] using hB) m

end Reflected

/-- At uniformly small absolute β, every diverging lattice lag gives zero
after taking the volume limsup first, along any growing even side lengths. -/
theorem small_vanish_even (n : ℕ → ℕ → ℕ) [∀ k v, NeZero (n k v * 2)]
    (hn : ∀ k, Tendsto (n k) atTop atTop)
    (b : ℕ → ℝ) (hb : ∀ᶠ k in atTop, |b k| ≤ 1/32768)
    (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) :
    volumeFirst (fun k v => n k v * 2) b p = 0 := by
  let G := fun k => limsup (fun v => rowNorm (n k v * 2) (b k) (p k)) atTop
  have hlo (k : ℕ) : 0 ≤ G k := by
    have h₀ (v) : 0 ≤ rowNorm (n k v * 2) (b k) (p k) := norm_nonneg _
    have h₁ (v) : rowNorm (n k v * 2) (b k) (p k) ≤ 1 := row_le_one _ _ _ _
    exact le_limsup_of_frequently_le (Eventually.of_forall h₀).frequently
      ⟨1, eventually_map.mpr (Eventually.of_forall h₁)⟩
  let a := Real.sqrt (2/15)
  have ha : 0 < a := Real.sqrt_pos.mpr (by norm_num)
  have hu (m : ℕ) : ∀ᶠ k in atTop, G k ≤ Real.sqrt 2 / (1+a)^m := by
    filter_upwards [hb, hp.eventually (eventually_ge_atTop ((m+1)*2))] with k hk hpk
    rw [exp_rate ha]
    unfold G
    apply limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le
      ⟨0, eventually_map.mpr (Eventually.of_forall (fun v => norm_nonneg _))⟩)
    filter_upwards [(hn k).eventually (eventually_ge_atTop (p k+m+8))] with v hv
    refine scaled_row (n := n k v) (h := 2) 0 (b k) (by omega) le_rfl ha 0 m (p k) ?_ ?_ ?_
    · unfold a
      rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/15)]
      exact small_step le_rfl hk
    · simpa only [pow_zero, one_mul] using hpk
    · simp only [pow_zero, one_mul]
      omega
  change limsup G atTop = 0
  have ht : Tendsto (fun m : ℕ => Real.sqrt 2 / (1+a)^m) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by linarith : 1 < 1+a))
  refine le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun m => ?_)) ?_
  · exact limsup_le_of_le (IsCoboundedUnder.of_frequently_ge
      (Eventually.of_forall hlo).frequently) (hu m)
  · exact le_limsup_of_frequently_le (Eventually.of_forall hlo).frequently
      ⟨_, eventually_map.mpr (hu 0)⟩

theorem small_vanish (b : ℕ → ℝ) (hb : ∀ᶠ k in atTop, |b k| ≤ 1/32768)
    (p : ℕ → ℕ) (hp : Tendsto p atTop atTop) :
    volumeFirst (fun _ v : ℕ => (v+8)*2) b p = 0 :=
  small_vanish_even (fun _ v => v+8)
    (fun _ => tendsto_atTop_mono (fun v => Nat.le_add_right v 8) tendsto_id) b hb p hp


namespace Reflected

/-- At fixed cutoff we may start at any strictly positive separation.
The k-dependent normalization is charged only at this new baseline. -/
theorem shifted_volume (M n : ℕ → ℕ) (h : ℕ)
    [∀ v, NeZero (M v)] [∀ v, NeZero (n v*h)]
    (β : ℝ) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a) (r s : ℕ)
    (F : ∀ v, C(LatticeConfig 2 (2*M v), ℝ))
    (hvol : Tendsto M atTop atTop)
    (hL : ∀ v, 2*M v = n v*h)
    (htest : ∀ᶠ v in atTop, PinnedTest 0 β (n v) h (stepC (a^2/4^r)))
    (hF : ∀ᶠ v in atTop, InTimes 0 (fun p => p < s*h) (F v))
    {C : ℝ} (hC : ∀ᶠ v in atTop, sigmaW β (F v) ≤ C) (b m : ℕ) :
    0 ≤ limsup (fun v => connected β (F v) (2^r*h) (b+m)) atTop ∧
    limsup (fun v => connected β (F v) (2^r*h) (b+m)) atTop ≤
      ((1+a)⁻¹ ^ 2)^m * limsup (fun v => connected β (F v) (2^r*h) b) atTop := by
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
  have hpos (j : ℕ) : ∀ᶠ v in atTop, 0 ≤ G j v := by
    filter_upwards [hhalf j] with v hv
    have he := multiPointConnGram_even_nonneg β (F v).continuous ((j+1)*W) hv
    rw [← Nat.mul_assoc] at he
    exact he
  have hdec (j : ℕ) : ∀ᶠ v in atTop, G j v ≤ (Real.sqrt 2 * C^2) * ((1+a)⁻¹ ^ 2)^j := by
    let D := 2*(j+1)*W + s*h + s*h
    filter_upwards [htest, hF, hC, hn.eventually (eventually_ge_atTop
        (8+D+(s+2^r*(2*j))))] with v ht hf hc hv
    have hroom : D ≤ (n v-(s+2^r*(2*j)))*h :=
      (show D ≤ n v-(s+2^r*(2*j)) by omega).trans (Nat.le_mul_of_pos_right _ (by omega))
    have he := gram_upper β (hL v) (by omega) hh ha r s j ht (F v) hf hroom
    exact (le_abs_self _).trans (he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) hc 2)
        (Real.sqrt_nonneg _)) (by positivity)))
  have hl (j : ℕ) : ∀ᶠ v in atTop, G (j+1) v ^ 2 ≤ G j v * G (j+2) v := by
    filter_upwards [hhalf j, hhalf (j+2)] with v hu hv
    have he := multiPointConnGram_threePoint_logConvex β (F v).continuous (j+1) W hu
      (by rw [show j+1+2 = j+2+1 by omega]; exact hv)
    rw [show j+1+2 = j+2+1 by omega] at he
    exact he

  let q := (1+a)⁻¹ ^ 2
  have hm := profile_estimate (fun j => G (b+j)) (C := Real.sqrt 2 * C^2 * q^b)
    (q := q) (by unfold q; positivity) (fun j => hpos _) (by
      intro j
      rw [mul_assoc, ← pow_add]
      exact hdec _) (by
      intro j
      simpa only [← Nat.add_assoc] using hl (b+j)) m
  simpa only [Nat.add_zero] using hm

/-- A correlation surviving an additional m steps bounds the permissible
distance below the 1/2 threshold. No small-β hypothesis enters here. -/
theorem pin_budget (M n : ℕ → ℕ) (h : ℕ)
    [∀ v, NeZero (M v)] [∀ v, NeZero (n v*h)]
    (β : ℝ) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a) (s : ℕ)
    (F : ∀ v, C(LatticeConfig 2 (2*M v), ℝ))
    (hvol : Tendsto M atTop atTop)
    (hL : ∀ v, 2*M v = n v*h)
    (htest : ∀ᶠ v in atTop, PinnedTest 0 β (n v) h (stepC (a^2)))
    (hF : ∀ᶠ v in atTop, InTimes 0 (fun p => p < s*h) (F v))
    {C : ℝ} (hC : ∀ᶠ v in atTop, sigmaW β (F v) ≤ C) (b m : ℕ)
    {η B : ℝ} (hη : 0 < η)
    (hB : limsup (fun v => connected β (F v) h b) atTop ≤ B)
    (hs : η ≤ limsup (fun v => connected β (F v) h (b+m)) atTop) :
    η * (1 + (m:ℝ)*a)^2 ≤ B := by
  have hh' := (shifted_volume M n h β hh ha 0 s F hvol hL
    (by simpa only [pow_zero, div_one] using htest) hF hC b m).2
  simp only [pow_zero, one_mul] at hh'
  have hb := hs.trans hh'
  rw [← pow_mul, Nat.mul_comm 2 m, pow_mul, inv_pow, inv_pow, inv_mul_eq_div] at hb
  have hbd := (le_div_iff₀ (by positivity : 0 < ((1+a)^m)^2)).mp hb
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (one_add_mul_le_pow (show -2 ≤ a by linarith) m) 2) hη.le).trans (hbd.trans hB)


/-- If the permitted gain is exceeded, arbitrarily large volumes have
an actual positive signed deficit at some pinned spatial boundary. -/
theorem pin_violation (M n : ℕ → ℕ) (h : ℕ)
    [∀ v, NeZero (M v)] [∀ v, NeZero (n v*h)]
    (β : ℝ) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a) (s : ℕ)
    (F : ∀ v, C(LatticeConfig 2 (2*M v), ℝ))
    (hvol : Tendsto M atTop atTop)
    (hL : ∀ v, 2*M v = n v*h)
    (hF : ∀ᶠ v in atTop, InTimes 0 (fun p => p < s*h) (F v))
    {C : ℝ} (hC : ∀ᶠ v in atTop, sigmaW β (F v) ≤ C) (b m : ℕ)
    {η B : ℝ} (hη : 0 < η)
    (hB : limsup (fun v => connected β (F v) h b) atTop ≤ B)
    (hs : η ≤ limsup (fun v => connected β (F v) h (b+m)) atTop)
    (htoo : B < η * (1 + (m:ℝ)*a)^2) :
    ∃ᶠ v in atTop, ∃ i j : Fin (n v), i ≠ j ∧ ¬ Apart i j ∧
      ¬ SpatialTest 0 β (mask (h:=h) 0 i) (mask (h:=h) 0 j) (stepC (a^2)) := by
  intro hno
  have ht : ∀ᶠ v in atTop, PinnedTest 0 β (n v) h (stepC (a^2)) := by
    filter_upwards [hno] with v hv
    intro i j hi hj
    by_contra he
    exact hv ⟨i, j, hi, hj, he⟩
  exact (not_lt_of_ge (pin_budget M n h β hh ha s F hvol hL ht hF hC b m hη hB hs)) htoo

/-- If the microscopic gain times the number of extra steps diverges, the
later volume envelope tends to zero, even with unbounded cutoff variance. -/
theorem loss_of_signal (M n : ℕ → ℕ → ℕ) (H s b m : ℕ → ℕ)
    [∀ k v, NeZero (M k v)] [∀ k v, NeZero (n k v*H k)]
    (β : ℕ → ℝ) (t : ℕ → ℝ) (htp : ∀ k, 0 < t k)
    (F : ∀ k v, C(LatticeConfig 2 (2*M k v), ℝ))
    (hh : ∀ k, 2 ≤ H k) (hvol : ∀ k, Tendsto (M k) atTop atTop)
    (hL : ∀ k v, 2*M k v = n k v*H k)
    (ht : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      PinnedTest 0 (β k) (n k v) (H k) (stepC (t k ^ 2)))
    (hF : ∀ᶠ k in atTop, ∀ᶠ v in atTop, InTimes 0 (fun p => p < s k*H k) (F k v))
    (hC : ∀ᶠ k in atTop, ∃ C : ℝ, ∀ᶠ v in atTop, sigmaW (β k) (F k v) ≤ C)
    {B : ℝ} (hB : ∀ᶠ k in atTop,
      limsup (fun v => connected (β k) (F k v) (H k) (b k)) atTop ≤ B)
    (hmt : Tendsto (fun k => (m k : ℝ) * t k) atTop atTop) :
    Tendsto (fun k => limsup (fun v =>
      connected (β k) (F k v) (H k) (b k + m k)) atTop) atTop (nhds 0) := by
  let G := fun k => limsup (fun v =>
      connected (β k) (F k v) (H k) (b k + m k)) atTop
  have hbig : Tendsto (fun k => (1 + (m k : ℝ) * t k)^2) atTop atTop := by
    apply tendsto_atTop_mono' _ _ hmt
    filter_upwards with k
    nlinarith [sq_nonneg ((m k : ℝ) * t k + 1/2)]
  have hupper : ∀ᶠ k in atTop, 0 ≤ G k ∧ G k ≤ max B 0 / (1 + (m k : ℝ) * t k)^2 := by
    filter_upwards [ht, hF, hC, hB] with k hk hf hc hl
    obtain ⟨C, hv⟩ := hc
    have hp := (shifted_volume (M k) (n k) (H k) (β k) (hh k) (htp k) 0 (s k)
      (F k) (hvol k) (hL k) (by simpa only [pow_zero, div_one] using hk)
      hf hv (b k) (m k)).1
    have hn : 0 ≤ G k := by simpa only [pow_zero, one_mul] using hp
    refine ⟨hn, ?_⟩
    rcases hn.eq_or_lt with he | he
    · rw [← he]
      exact div_nonneg (le_max_right _ _) (sq_nonneg _)
    have hpos := htp k
    apply (le_div_iff₀ (by positivity : 0 < (1 + (m k : ℝ) * t k)^2)).mpr
    exact (pin_budget (M k) (n k) (H k) (β k) (hh k) hpos (s k) (F k)
      (hvol k) (hL k) hk hf hv (b k) (m k) he hl le_rfl).trans (le_max_left _ _)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop hbig) (hupper.mono fun _ h => h.1)
    (hupper.mono fun _ h => h.2)

/-- A corollary with no assumed local estimate on the Wilson action. -/
theorem small_loss_of_signal (M n : ℕ → ℕ → ℕ) (H s b m : ℕ → ℕ)
    [∀ k v, NeZero (M k v)] [∀ k v, NeZero (n k v*H k)]
    (β : ℕ → ℝ) (hb : ∀ᶠ k in atTop, |β k| ≤ 1/32768)
    (F : ∀ k v, C(LatticeConfig 2 (2*M k v), ℝ))
    (hh : ∀ k, 2 ≤ H k) (hvol : ∀ k, Tendsto (M k) atTop atTop)
    (hL : ∀ k v, 2*M k v = n k v*H k)
    (hF : ∀ᶠ k in atTop, ∀ᶠ v in atTop, InTimes 0 (fun p => p < s k*H k) (F k v))
    (hC : ∀ᶠ k in atTop, ∃ C : ℝ, ∀ᶠ v in atTop, sigmaW (β k) (F k v) ≤ C)
    {B : ℝ} (hB : ∀ᶠ k in atTop,
      limsup (fun v => connected (β k) (F k v) (H k) (b k)) atTop ≤ B)
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun k => limsup (fun v =>
      connected (β k) (F k v) (H k) (b k + m k)) atTop) atTop (nhds 0) := by
  have ha : 0 < Real.sqrt (2/15) := Real.sqrt_pos.mpr (by norm_num)
  refine loss_of_signal M n H s b m β (fun _ => Real.sqrt (2/15)) (fun _ => ha)
    F hh hvol hL ?_ hF hC hB ?_
  · filter_upwards [hb] with k hk
    apply Eventually.of_forall
    intro v
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2/15)]
    simpa only [pow_zero, div_one] using small_step (n := n k v) (hh k) hk
  · exact (tendsto_natCast_atTop_atTop.comp hm).atTop_mul_const ha

end Reflected

end R35.Block
