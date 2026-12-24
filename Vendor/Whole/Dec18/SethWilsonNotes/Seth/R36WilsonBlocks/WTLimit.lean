import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTProducts
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.LogConvexGap
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.WTScale

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped RealInnerProductSpace
noncomputable section
namespace R35.Block

open Filter R35.Spokes

section Volume
variable {N : ℕ → ℕ → ℕ} [∀ k v, NeZero (N k v)] (b : ℕ → ℝ) (p : ℕ → ℕ)

/-- First pass to compatible larger volumes at the fixed cutoff.
The outer limsup then refines the cutoff. -/
private theorem wt_volume {c : ℝ}
    (h : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      rowNorm (N k v) (b k) (p k) ≤ c) :
    volumeFirst N b p ≤ c := by
  have hlo (k : ℕ) : 0 ≤ limsup (fun v => rowNorm (N k v) (b k) (p k)) atTop := by
    have hu (v) : 0 ≤ rowNorm (N k v) (b k) (p k) := norm_nonneg _
    have hb (v) : rowNorm (N k v) (b k) (p k) ≤ 1 := row_le_one _ _ _ _
    exact le_limsup_of_frequently_le (Eventually.of_forall hu).frequently
      ⟨1, eventually_map.mpr (Eventually.of_forall hb)⟩
  unfold volumeFirst
  apply limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le
    ⟨0, eventually_map.mpr (Eventually.of_forall hlo)⟩)
  filter_upwards [h] with k hk
  apply limsup_le_of_le (IsBoundedUnder.isCoboundedUnder_le
    ⟨0, eventually_map.mpr (Eventually.of_forall (fun v => norm_nonneg _))⟩)
  filter_upwards [hk] with v hv
  exact hv


end Volume

theorem scaled_row {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
    (hn : 8 ≤ n) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a) (r m p : ℕ)
    (htest : PinnedTest d β n h (stepC (a^2/4^r)))
    (hp : (2^r*m+1)*h ≤ p) (hq : p < (n-2^r*m)*h) :
    ‖rowTransfer d β (0 : ZMod (n*h)) (p : ZMod (n*h))‖ ≤
      Real.sqrt 2 * Real.exp (-(Real.log (1+a) * m)) := by
  rw [← micro_sq] at htest
  rw [← exp_rate ha]
  exact (tilt_row d β hn hh (micro_pos ha r) htest (2^r*m) p hp hq).trans
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (micro_gain ha r m))

/-- The same hypothesis at each cutoff works simultaneously for every
fixed macroscopic lag. The volume threshold can depend on cutoff and lag. -/
theorem decay_volume_first (b : ℕ → ℝ) (r H : ℕ → ℕ) [∀ k, NeZero (H k)]
    {δ : ℝ} (hd : 0 < δ) (hh : ∀ k, 2 ≤ H k)
    (ht : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
      PinnedTest 0 (b k) (2^(r k)*(v+8)) (H k) (stepC (δ/4^(r k)))) :
    0 < Real.log (1+Real.sqrt δ) ∧
    ∀ (m : ℕ) (p : ℕ → ℕ), (∀ᶠ k in atTop, (2^r k*m+1)*H k ≤ p k) →
    volumeFirst (fun k v => 2^(r k)*(v+8)*H k) b p ≤
      Real.sqrt 2 * Real.exp (-(Real.log (1+Real.sqrt δ) * m)) := by
  have ha := Real.sqrt_pos.mpr hd
  refine ⟨Real.log_pos (by linarith), ?_⟩
  intro m p hp
  apply wt_volume
  filter_upwards [ht, hp] with k hk hpk
  filter_upwards [hk, eventually_ge_atTop (p k+2^r k*m)] with v hv hvk
  have hn : v+8 ≤ 2^r k*(v+8) := Nat.le_mul_of_pos_left _ (by positivity)
  have hu : p k < (2^r k*(v+8) - 2^r k*m)*H k :=
    lt_of_lt_of_le (by omega : p k < 2^r k*(v+8) - 2^r k*m)
      (Nat.le_mul_of_pos_right _ (by have := hh k; omega))
  exact scaled_row 0 (b k) (by omega) (hh k) ha (r k) m (p k)
    (by rw [Real.sq_sqrt hd.le]; exact hv) hpk hu

/-- At a physical spacing aₖ = τ / (4 Wₖ), rows pₖ = q Wₖ
are q τ/4 apart. The coefficient of q in the exponent stays positive. -/
theorem decay_physical (b : ℕ → ℝ) (r H : ℕ → ℕ) [∀ k, NeZero (H k)]
    {δ τ : ℝ} (hd : 0 < δ) (hτ : 0 < τ) (hh : ∀ k, 2 ≤ H k)
    (href : Tendsto (fun k => 2^(r k)*H k) atTop atTop)
    (ht : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
      PinnedTest 0 (b k) (2^(r k)*(v+8)) (H k) (stepC (δ/4^(r k)))) :
    let W := fun k => 2^(r k)*H k
    let a := fun k => τ / ((4 * W k : ℕ) : ℝ)
    let rate := 4 * Real.log (1 + Real.sqrt δ) / τ
    0 < rate ∧ Tendsto a atTop (nhds 0) ∧
    (∀ k, Tendsto (fun v : ℕ => a k * ((2^(r k)*(v+8)*H k : ℕ) : ℝ)) atTop atTop) ∧
    ∀ m : ℕ, (∀ k, a k * (((m+1)*W k : ℕ) : ℝ) = (m+1 : ℝ)*τ/4) ∧
      volumeFirst (fun k v => 2^(r k)*(v+8)*H k) b (fun k => (m+1)*W k) ≤
        Real.sqrt 2 * (1 + Real.sqrt δ) * Real.exp (-(rate * ((m+1 : ℝ)*τ/4))) := by
  intro W a rate
  obtain ⟨hp, hv⟩ := decay_volume_first b r H hd hh ht
  obtain ⟨_, haref, havol, _⟩ := pinned_stride b r H hτ hd hh href ht
  refine ⟨div_pos (by positivity) hτ, haref, havol, ?_⟩
  intro m
  constructor
  · intro k
    have hw : 0 < W k := Nat.mul_pos (by positivity) (by have := hh k; omega)
    unfold a
    push_cast
    field_simp
  · have hm (k : ℕ) : (2^r k*m+1)*H k ≤ (m+1)*W k := by
      unfold W
      rw [← Nat.mul_assoc, Nat.mul_comm (m+1), Nat.mul_add, Nat.mul_one]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add (le_refl _) (show 0 < (2 : ℕ)^r k by positivity))
    refine (hv m _ (Eventually.of_forall hm)).trans_eq ?_
    have he : -(rate * ((m+1 : ℝ)*τ/4)) =
        -(Real.log (1 + Real.sqrt δ) * m) - Real.log (1 + Real.sqrt δ) := by
      unfold rate
      field_simp
      ring
    rw [he, Real.exp_sub, Real.exp_log (by positivity : 0 < 1 + Real.sqrt δ)]
    field_simp

open scoped Topology


/-- Eventual log-convexity passes to the pointwise upper limits. -/
theorem profile_lc (g : ℕ → ℕ → ℝ) (hpos : ∀ m, ∀ᶠ v in atTop, 0 ≤ g m v)
    (hb : ∀ m, ∃ C : ℝ, ∀ᶠ v in atTop, g m v ≤ C)
    (hl : ∀ m, ∀ᶠ v in atTop, g (m+1) v ^ 2 ≤ g m v * g (m+2) v) (m : ℕ) :
    limsup (g (m+1)) atTop ^ 2 ≤ limsup (g m) atTop * limsup (g (m+2)) atTop := by
  have hu (j : ℕ) : IsBoundedUnder (· ≤ ·) atTop (g j) := by
    obtain ⟨C, hC⟩ := hb j
    exact ⟨C, eventually_map.mpr hC⟩
  have hp : 0 ≤ᶠ[atTop] g (m+2) := hpos (m+2)
  refine le_trans ?_ (limsup_mul_le (hpos m).frequently (hu m) hp (hu (m+2)))
  apply le_limsup_of_le (isBoundedUnder_le_mul_of_nonneg
    (hpos m).frequently (hu m) hp (hu (m+2)))
  intro b h
  have hs : ∀ᶠ v in atTop, g (m+1) v ^ 2 ≤ b := by
    filter_upwards [hl m, h] with v hv hv'
    exact hv.trans hv'
  obtain ⟨v, hv⟩ := hs.exists
  have hn := (sq_nonneg _).trans hv
  have hm := le_limsup_of_frequently_le (hpos (m+1)).frequently (hu (m+1))
  apply (Real.le_sqrt hm hn).mp
  exact limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (hpos (m+1)).frequently)
    (hs.mono fun _ h' => Real.le_sqrt_of_sq_le h')


/-- The prefactor may depend on cutoff. The volume envelope contracts
relative to its own first separated value, with no prefactor left. -/
theorem profile_estimate (g : ℕ → ℕ → ℝ) {q C : ℝ} (hq : 0 < q)
    (hpos : ∀ m, ∀ᶠ v in atTop, 0 ≤ g m v)
    (hb : ∀ m, ∀ᶠ v in atTop, g m v ≤ C*q^m)
    (hl : ∀ m, ∀ᶠ v in atTop, g (m+1) v ^ 2 ≤ g m v * g (m+2) v) (m : ℕ) :
    0 ≤ limsup (g m) atTop ∧
    limsup (g m) atTop ≤ q^m * limsup (g 0) atTop := by
  let G := fun i => limsup (g i) atTop
  have hp (i : ℕ) : 0 ≤ G i :=
    le_limsup_of_frequently_le (hpos i).frequently ⟨C*q^i, eventually_map.mpr (hb i)⟩
  have hu (i : ℕ) : G i ≤ C*q^i :=
    limsup_le_of_le (IsCoboundedUnder.of_frequently_ge (hpos i).frequently) (hb i)
  have hc := profile_lc g hpos (fun i => ⟨_, hb i⟩) hl
  have hr (j : ℕ) : G (j+1) ≤ q * G j := by
    have h := YMCentre.LogConvexGap.seq_ratio_le (n := fun k => G (j+k))
      (fun k => hp _) (fun k => by simpa only [← Nat.add_assoc] using hc (j+k))
      (K := (C*q^j)^2) hq (by
        intro s
        refine ⟨s, le_rfl, ?_⟩
        have he := pow_le_pow_left₀ (hp (j+s)) (hu (j+s)) 2
        rw [pow_add, ← mul_assoc, mul_pow, ← pow_mul, Nat.mul_comm s 2, pow_mul] at he
        exact he)
    simpa only [Nat.add_zero] using h
  refine ⟨hp m, ?_⟩
  change G m ≤ q^m * G 0
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc]
    exact (hr m).trans (mul_le_mul_of_nonneg_left ih hq.le)

open StatementsV3
namespace Reflected

def connected {M : ℕ} [NeZero M] (β : ℝ) (F : C(LatticeConfig 2 (2*M), ℝ))
    (W m : ℕ) : ℝ :=
  multiPointConnGram β F 0 ((2*(m+1)*W : ℕ) : ZMod (2*M))

/-- Transport along equality of the side lengths. -/
private theorem window_at {n h L : ℕ} [NeZero (n*h)] [NeZero L] (β : ℝ)
    (hL : L = n*h) (hn : 8 ≤ n) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a)
    (r s m : ℕ) (htest : PinnedTest 0 β n h (stepC (a^2/4^r)))
    (F G : C(LatticeConfig 2 L, ℝ))
    (hF : InTimes 0 (fun p => p < (s+1)*h) F)
    (hG : InTimes 0 (fun p => (s+2^r*m+1)*h ≤ p ∧ p < (n-(s+2^r*m))*h) G) :
    |wilsonExpectation 2 L β (fun U => F U * G U) -
      wilsonExpectation 2 L β F * wilsonExpectation 2 L β G| ≤
      Real.sqrt 2 * Real.exp (-(Real.log (1+a) * m)) * sigmaW β F * sigmaW β G := by
  subst L
  exact window_cov 0 β hn hh ha r s m htest F G hF hG

theorem gram_upper {n h M : ℕ} [NeZero M] [NeZero (n*h)] (β : ℝ)
    (hL : 2*M = n*h) (hn : 8 ≤ n) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a)
    (r s m : ℕ) (htest : PinnedTest 0 β n h (stepC (a^2/4^r)))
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
  have he := window_at β hL hn hh ha r s (2*m) htest _ _ hJ hG
  rw [translated_cov, mirror_sigma, move_sigma, ← exp_rate ha] at he
  change |connected β F (2^r*h) m| ≤ _ at he
  refine he.trans_eq ?_
  rw [← pow_mul, inv_pow, div_eq_mul_inv]
  ring

/-- At fixed cutoff, take the volume upper limit separately for each
positive separation. The variance bound may depend arbitrarily on cutoff. -/
theorem reflected_volume (M n : ℕ → ℕ) (h : ℕ)
    [∀ v, NeZero (M v)] [∀ v, NeZero (n v*h)]
    (β : ℝ) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a) (r s : ℕ)
    (F : ∀ v, C(LatticeConfig 2 (2*M v), ℝ))
    (hvol : Tendsto M atTop atTop)
    (hL : ∀ v, 2*M v = n v*h)
    (htest : ∀ᶠ v in atTop, PinnedTest 0 β (n v) h (stepC (a^2/4^r)))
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
    have he := gram_upper β (hL v) (by omega) hh ha r s j ht (F v) hf hroom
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
theorem reflected_refinement (M n : ℕ → ℕ → ℕ) (H r s : ℕ → ℕ)
    [∀ k v, NeZero (M k v)] [∀ k v, NeZero (n k v*H k)]
    (β : ℕ → ℝ) {δ : ℝ} (hd : 0 < δ)
    (F : ∀ k v, C(LatticeConfig 2 (2*M k v), ℝ))
    (hh : ∀ k, 2 ≤ H k) (hvol : ∀ k, Tendsto (M k) atTop atTop)
    (hL : ∀ k v, 2*M k v = n k v*H k)
    (ht : ∀ᶠ k in atTop, ∀ᶠ v in atTop,
      PinnedTest 0 (β k) (n k v) (H k) (stepC (δ/4^r k)))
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
    exact reflected_volume (M k) (n k) (H k) (β k) (hh k) (Real.sqrt_pos.mpr hd)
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

end Reflected

end R35.Block
