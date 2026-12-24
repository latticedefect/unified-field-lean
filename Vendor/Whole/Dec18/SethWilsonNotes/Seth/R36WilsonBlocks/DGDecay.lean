import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DGSupport
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DGScale
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.DGFinite

-- PORT: the next two options are the build options of the source project (its lakefile).
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter StatementsV3 YMSpec YMCentre.Reflection YMCentre.OSGapConverter YMCentre.OSGapSchedule
noncomputable section
namespace R35.Block.Reflected

open scoped Topology

def SubexpCost (N : ℕ → ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ c : ℝ, 1 < c → ∀ᶠ k in atTop, f k ≤ c ^ (N k)

def wordCost (E : EvenContinuumSchwingerData 2) {r : ℕ} (ops : Fin r → E.Obs)
    (xs : Fin r → Spacetime4D) (k : ℕ) : ℝ :=
  @sigmaW (2 * E.M_k k) ⟨(even_pos (E.M_pos k)).ne'⟩ (E.β_k k) (gramProbe E k ops xs) ^ 2

def samples (E : EvenContinuumSchwingerData 2) {r : ℕ} (ops : Fin r → E.Obs)
    (xs : Fin r → Spacetime4D) (W : ℕ → ℕ) (m k : ℕ) : ℝ :=
  @connected (E.M_k k) ⟨(E.M_pos k).ne'⟩ (E.β_k k) (gramProbe E k ops xs) (W k) m

/-- A finite-torus statement independent of continuum packages, clustering,
reconstruction and a prescribed coupling trajectory. Good tests and costs
must coincide at arbitrarily late indices for each growth factor. -/
theorem diagonal_raw (M n H r : ℕ → ℕ) [∀ k, NeZero (M k)] [∀ k, NeZero (n k*H k)]
    (β : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (hh : ∀ k, 2 ≤ H k)
    (hl : ∀ k, 2*M k = n k*H k)
    (F : ∀ k, C(LatticeConfig 2 (2*M k), ℝ)) {S : ℕ}
    (hs : ∀ᶠ k in atTop, InTimes 0 (fun j => j < S*(2^(r k)*H k)) (F k))
    (hg : Tendsto (fun k => horizon (M k) (2^(r k)*H k)) atTop atTop)
    (hj : ∀ c : ℝ, 1 < c → ∃ᶠ k in atTop,
      PinnedTest 0 (β k) (n k) (H k) (stepC (a^2/4^(r k))) ∧
      (sigmaW (β k) (F k))^2 ≤ c^(horizon (M k) (2^(r k)*H k)))
    {G : ℕ → ℝ}
    (hlim : ∀ m, Tendsto (fun k => connected (β k) (F k) (2^(r k)*H k) m) atTop (𝓝 (G m))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, G m ≤ B * ((1+a)⁻¹ ^ 2)^m := by
  let W := fun k => 2^(r k)*H k
  let N := fun k => horizon (M k) (W k)
  let q := (1+a)⁻¹ ^ 2
  have hq : 0 < q := by unfold q; positivity
  let B := max (Real.sqrt 2) (G 0 + 1)
  have hb : Real.sqrt 2 ≤ B := le_max_left _ _
  have hb₀ : ∀ᶠ k in atTop, connected (β k) (F k) (W k) 0 ≤ B :=
    ((hlim 0).eventually (gt_mem_nhds (show G 0 < B by
      exact (lt_add_one _).trans_le (le_max_right _ _)))).mono fun _ h => h.le
  refine ⟨B, (Real.sqrt_nonneg _).trans hb, ?_⟩
  intro m
  change G m ≤ B * q^m
  have hcont : Tendsto (fun y : ℝ => B*y^m) (𝓝[>] q) (𝓝 (B*q^m)) :=
    (continuous_const.mul (continuous_id.pow m)).continuousWithinAt
  apply ge_of_tendsto hcont
  filter_upwards [self_mem_nhdsWithin] with y hy
  change q < y at hy
  have hyq := hj (y/q) ((one_lt_div hq).mpr hy)
  apply le_of_tendsto_of_frequently (hlim m)
  intro he
  apply hyq
  filter_upwards [he, hs, hb₀, hg.eventually (eventually_ge_atTop (max (3*S+2) m))]
    with k hnot hf hbase hlarge
  rintro ⟨hk,hcost⟩
  apply hnot
  obtain ⟨hn, hhalf, hroom⟩ := horizon_room (r := r k) (S := S) (hl k) (hh k)
    ((le_max_left _ _).trans hlarge)
  have hf' : InTimes 0 (fun j => j < (S*2^(r k))*H k) (F k) := by
    rw [Nat.mul_assoc]
    exact hf
  refine finite_envelope (β k) (hl k) hn (hh k) ha (r k) (S*2^(r k)) (N k)
    hk (F k) hf' hhalf hroom (hq.trans hy) hbase ?_ m
    ((le_max_right _ _).trans hlarge)
  change Real.sqrt 2 * (sigmaW (β k) (F k))^2 * q^(N k) ≤ B * y^(N k)
  calc
    _ ≤ B * (y/q)^(N k) * q^(N k) := by
      have hw : 0 ≤ (sigmaW (β k) (F k))^2 := sq_nonneg _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hb hcost hw ((Real.sqrt_nonneg _).trans hb)) (pow_pos hq _).le
    _ = _ := by rw [mul_assoc, ← mul_pow, div_mul_cancel₀ _ hq.ne']


/-- The limit contracts from every starting lag, including a zero baseline.
The only convergence assumptions are existence of the fixed-lag limits. -/
theorem diagonal_ratio (M n H r : ℕ → ℕ) [∀ k, NeZero (M k)] [∀ k, NeZero (n k*H k)]
    (β : ℕ → ℝ) {a : ℝ} (ha : 0 < a) (hh : ∀ k, 2 ≤ H k)
    (hl : ∀ k, 2*M k = n k*H k)
    (F : ∀ k, C(LatticeConfig 2 (2*M k), ℝ)) {S : ℕ}
    (hs : ∀ᶠ k in atTop, InTimes 0 (fun j => j < S*(2^(r k)*H k)) (F k))
    (hg : Tendsto (fun k => horizon (M k) (2^(r k)*H k)) atTop atTop)
    (hj : ∀ c : ℝ, 1 < c → ∃ᶠ k in atTop,
      PinnedTest 0 (β k) (n k) (H k) (stepC (a^2/4^(r k))) ∧
      (sigmaW (β k) (F k))^2 ≤ c^(horizon (M k) (2^(r k)*H k)))
    {G : ℕ → ℝ}
    (hlim : ∀ m, Tendsto (fun k => connected (β k) (F k) (2^(r k)*H k) m) atTop (𝓝 (G m))) (j m : ℕ) :
    0 ≤ G j ∧ G (j+m) ≤ G j * ((1+a)⁻¹ ^ 2)^m := by
  let W := fun k => 2^(r k)*H k
  let q := (1+a)⁻¹ ^ 2
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨C, _, hu⟩ := diagonal_raw M n H r β ha hh hl F hs hg hj hlim
  have hhalf (i : ℕ) : ∀ᶠ k in atTop,
      YMCentre.Reflection.SupportedOnPosHalf
        (timeShiftObs (((i+1)*W k : ℕ) : ZMod (2*M k)) (F k)) := by
    filter_upwards [hs, hg.eventually (eventually_ge_atTop (max (3*S+2) i))] with k hf hk
    obtain ⟨_, hhf, _⟩ := horizon_room (r := r k) (S := S) (hl k) (hh k)
      ((le_max_left _ _).trans hk)
    rw [Nat.mul_assoc S] at hhf
    exact move_positive hf _ ((Nat.add_le_add
      (Nat.mul_le_mul_right (W k) (Nat.succ_le_succ ((le_max_right _ _).trans hk)))
      le_rfl).trans hhf)
  have hp (i : ℕ) : 0 ≤ G i := by
    apply ge_of_tendsto (hlim i)
    filter_upwards [hhalf i] with k hk
    have he := multiPointConnGram_even_nonneg (β k) (F k).continuous ((i+1)*W k) hk
    rw [← Nat.mul_assoc] at he
    exact he
  have hc (i : ℕ) : G (i+1)^2 ≤ G i * G (i+2) := by
    apply le_of_tendsto_of_tendsto ((hlim (i+1)).pow 2) ((hlim i).mul (hlim (i+2)))
    filter_upwards [hhalf i, hhalf (i+2)] with k hlo hhi
    have he := multiPointConnGram_threePoint_logConvex (β k) (F k).continuous (i+1) (W k)
      hlo (by rw [show i+1+2 = i+2+1 by omega]; exact hhi)
    rw [show i+1+2 = i+2+1 by omega] at he
    exact he
  have hr (i : ℕ) : G (i+1) ≤ q * G i := by
    have h := YMCentre.LogConvexGap.seq_ratio_le (n := fun k => G (i+k))
      (fun k => hp _) (fun k => by simpa only [← Nat.add_assoc] using hc (i+k))
      (K := (C*q^i)^2) hq (by
        intro s
        refine ⟨s, le_rfl, ?_⟩
        have he : G (i+s)^2 ≤ (C*q^(i+s))^2 := pow_le_pow_left₀ (hp _) (hu _) 2
        rw [pow_add, ← mul_assoc, mul_pow, ← pow_mul q s 2, Nat.mul_comm s 2,
          pow_mul q 2 s] at he
        exact he)
    simpa only [Nat.add_zero] using h
  refine ⟨hp j, ?_⟩
  change G (j+m) ≤ G j * q^m
  induction m with
  | zero => simp
  | succ m ih =>
    refine (hr (j+m)).trans ((mul_le_mul_of_nonneg_left ih hq.le).trans_eq ?_)
    rw [pow_succ]
    ring

/-- The permitted growth is measured against available physical time,
rather than the number of microscopic lattice sites. -/
theorem diagonal_word (E : EvenContinuumSchwingerData 2)
    (n H r : ℕ → ℕ) [∀ k, NeZero (n k*H k)] {τ a : ℝ}
    (hτ : 0 < τ) (ha : 0 < a) (hh : ∀ k, 2 ≤ H k)
    (hl : ∀ k, 2*E.M_k k = n k*H k)
    (hal : ∀ᶠ k in atTop, 2*((2^(r k)*H k : ℕ) : ℝ)*E.a_k k = τ)
    (ht : ∃ᶠ k in atTop, PinnedTest 0 (E.β_k k) (n k) (H k) (stepC (a^2/4^(r k))))
    {p : ℕ} (ops : Fin p → E.Obs) (xs : Fin p → Spacetime4D) (hp : ∀ i, 0 < xs i 0)
    (hc : SubexpCost (fun k => horizon (E.M_k k) (2^(r k)*H k)) (wordCost E ops xs))
    {G : ℕ → ℝ}
    (hlim : ∀ m, Tendsto (samples E ops xs (fun k => 2^(r k)*H k) m) atTop (𝓝 (G m))) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ m : ℕ, G m ≤ B * ((1+a)⁻¹ ^ 2)^m := by
  let : ∀ k, NeZero (E.M_k k) := fun k => ⟨(E.M_pos k).ne'⟩
  let W := fun k => 2^(r k)*H k
  obtain ⟨S, hs⟩ := grid_support E ops xs hp W hτ hal
  have he := diagonal_ratio E.M_k n H r E.β_k ha hh hl (fun k => gramProbe E k ops xs)
    (S := S) hs (horizon_grows E.M_k W E.a_k E.a_pos E.phys_vol_tendsto_top hτ hal)
    (fun c h => ht.and_eventually (hc c h)) hlim 0
  exact ⟨G 0, (he 0).1, fun m => by simpa only [Nat.zero_add] using (he m).2⟩

private theorem dg_variance_le {L : ℕ} [NeZero L] (β : ℝ)
    (F : C(LatticeConfig 2 L, ℝ)) {D : ℝ} (h : ∀ U, |F U| ≤ D) :
    sigmaW β F ^ 2 ≤ D^2 := by
  have he := fluct_cov 0 β F F
  rw [real_inner_self_eq_norm_sq, R35.Spokes.physical_norm] at he
  change sigmaW β F ^ 2 = _ at he
  rw [he]
  refine (sub_le_self _ (mul_self_nonneg _)).trans ((le_abs_self _).trans ?_)
  apply abs_wilsonExpectation_le
  intro U
  rw [abs_mul, ← sq]
  exact pow_le_pow_left₀ (abs_nonneg _) (h U) 2

/-- A uniform bound at a single site for each label controls the variance
of every fixed finite word, including words with coincident insertions. -/
theorem cost_single (E : EvenContinuumSchwingerData 2) (N : ℕ → ℕ)
    (hg : Tendsto N atTop atTop)
    (hs : ∀ O : E.Obs, ∀ c : ℝ, 1 < c → ∀ᶠ k in atTop, ∀ U, |E.latObs k O 0 U| ≤ c^(N k))
    {r : ℕ} (ops : Fin r → E.Obs) (xs : Fin r → Spacetime4D) :
    SubexpCost N (wordCost E ops xs) := by
  intro c hc
  have ht : Tendsto (fun d : ℝ => d^(r*2)) (nhdsWithin 1 (Set.Ioi 1)) (nhds (1:ℝ)) := by
    simpa only [one_pow] using
      (show ContinuousWithinAt (fun d : ℝ => d^(r*2)) (Set.Ioi 1) 1 from
        (continuous_id.pow (r*2)).continuousWithinAt).tendsto
  obtain ⟨d, hd, hdc⟩ := (eventually_mem_nhdsWithin.and (ht.eventually (gt_mem_nhds hc))).exists
  change 1 < d at hd
  change d^(r*2) < c at hdc
  have hd₀ : 0 < d := zero_lt_one.trans hd
  have hall : ∀ᶠ k in atTop, ∀ i : Fin r, ∀ U, |E.latObs k (ops i) 0 U| ≤ d^(N k) :=
    eventually_all.mpr fun i => hs (ops i) d hd
  filter_upwards [hall, hg.eventually (eventually_gt_atTop 0)] with k hk hk₀
  let : NeZero (2 * E.M_k k) := ⟨(even_pos (E.M_pos k)).ne'⟩
  have hword (U : LatticeConfig 2 (2*E.M_k k)) :
      |gramProbe E k ops xs U| ≤ (d^(N k))^r := by
    let y := fun i => continuumToLattice (2*E.M_k k) (E.a_k k) (xs i)
    change |∏ i, E.latObs k (ops i) (y i) U| ≤ _
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _i : Fin r, d^(N k) := by
        refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) ?_
        intro i _
        have hy := E.latObs_trans_covariant k (ops i) 0 (y i) U
        rw [zero_add] at hy
        rw [hy]
        exact hk i _
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine (dg_variance_le (E.β_k k) (gramProbe E k ops xs) hword).trans ?_
  rw [← pow_mul, ← pow_mul, Nat.mul_comm (N k) (r*2), pow_mul]
  exact (pow_lt_pow_left₀ hdc (pow_pos hd₀ _).le hk₀.ne').le

end R35.Block.Reflected
