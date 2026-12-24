import Vendor.Whole.Dec18.SethWilsonNotes.Seth.R36WilsonBlocks.RCCompare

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
private theorem rc_volume {c : ℝ}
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

theorem avg_scaled_row {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
    (hn : 8 ≤ n) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a) (r m p : ℕ)
    (htest : AveragedTest d β n h (stepC (a^2/4^r)))
    (hp : (2^r*m+1)*h ≤ p) (hq : p < (n-2^r*m)*h) :
    ‖rowTransfer d β (0 : ZMod (n*h)) (p : ZMod (n*h))‖ ≤
      Real.sqrt 2 * Real.exp (-(Real.log (1+a) * m)) := by
  rw [← micro_sq] at htest
  rw [← exp_rate ha]
  exact (avg_row d β hn hh (micro_pos ha r) htest (2^r*m) p hp hq).trans
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) (micro_gain ha r m))

/-- The same hypothesis at each cutoff works simultaneously for every
fixed macroscopic lag. The volume threshold can depend on cutoff and lag. -/
theorem avg_volume_first (b : ℕ → ℝ) (r H : ℕ → ℕ) [∀ k, NeZero (H k)]
    {δ : ℝ} (hd : 0 < δ) (hh : ∀ k, 2 ≤ H k)
    (ht : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
      AveragedTest 0 (b k) (2^(r k)*(v+8)) (H k) (stepC (δ/4^(r k)))) :
    0 < Real.log (1+Real.sqrt δ) ∧
    ∀ (m : ℕ) (p : ℕ → ℕ), (∀ᶠ k in atTop, (2^r k*m+1)*H k ≤ p k) →
    volumeFirst (fun k v => 2^(r k)*(v+8)*H k) b p ≤
      Real.sqrt 2 * Real.exp (-(Real.log (1+Real.sqrt δ) * m)) := by
  have ha := Real.sqrt_pos.mpr hd
  refine ⟨Real.log_pos (by linarith), ?_⟩
  intro m p hp
  apply rc_volume
  filter_upwards [ht, hp] with k hk hpk
  filter_upwards [hk, eventually_ge_atTop (p k+2^r k*m)] with v hv hvk
  have hn : v+8 ≤ 2^r k*(v+8) := Nat.le_mul_of_pos_left _ (by positivity)
  have hu : p k < (2^r k*(v+8) - 2^r k*m)*H k :=
    lt_of_lt_of_le (by omega : p k < 2^r k*(v+8) - 2^r k*m)
      (Nat.le_mul_of_pos_right _ (by have := hh k; omega))
  exact avg_scaled_row 0 (b k) (by omega) (hh k) ha (r k) m (p k)
    (by rw [Real.sq_sqrt hd.le]; exact hv) hpk hu

/-- At a physical spacing aₖ = τ / (4 Wₖ), rows pₖ = q Wₖ
are q τ/4 apart. The coefficient of q in the exponent stays positive. -/
theorem avg_physical (b : ℕ → ℝ) (r H : ℕ → ℕ) [∀ k, NeZero (H k)]
    {δ τ : ℝ} (hd : 0 < δ) (hτ : 0 < τ) (hh : ∀ k, 2 ≤ H k)
    (href : Tendsto (fun k => 2^(r k)*H k) atTop atTop)
    (ht : ∀ᶠ k : ℕ in atTop, ∀ᶠ v : ℕ in atTop,
      AveragedTest 0 (b k) (2^(r k)*(v+8)) (H k) (stepC (δ/4^(r k)))) :
    let W := fun k => 2^(r k)*H k
    let a := fun k => τ / ((4 * W k : ℕ) : ℝ)
    let rate := 4 * Real.log (1 + Real.sqrt δ) / τ
    0 < rate ∧ Tendsto a atTop (nhds 0) ∧
    (∀ k, Tendsto (fun v : ℕ => a k * ((2^(r k)*(v+8)*H k : ℕ) : ℝ)) atTop atTop) ∧
    ∀ m : ℕ, (∀ k, a k * (((m+1)*W k : ℕ) : ℝ) = (m+1 : ℝ)*τ/4) ∧
      volumeFirst (fun k v => 2^(r k)*(v+8)*H k) b (fun k => (m+1)*W k) ≤
        Real.sqrt 2 * (1 + Real.sqrt δ) * Real.exp (-(rate * ((m+1 : ℝ)*τ/4))) := by
  intro W a rate
  obtain ⟨hp, hv⟩ := avg_volume_first b r H hd hh ht
  have haref : Tendsto a atTop (nhds 0) := by
    have hu : Tendsto (fun k => 4 * (2^(r k)*H k)) atTop atTop :=
      tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ (by decide)) href
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hu)
  have havol (k : ℕ) : Tendsto (fun v : ℕ => a k * ((2^(r k)*(v+8)*H k : ℕ) : ℝ))
      atTop atTop := by
    have hk : 0 < H k := by have := hh k; omega
    have hv' : Tendsto (fun v : ℕ => 2^(r k)*(v+8)*H k) atTop atTop := by
      refine tendsto_atTop_mono (fun v => ?_) tendsto_id
      exact (Nat.le_add_right v 8).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
        (Nat.le_mul_of_pos_right _ hk))
    exact (tendsto_natCast_atTop_atTop.comp hv').const_mul_atTop (by unfold a W; positivity)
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

open StatementsV3 R35.Cut YMIRBasin.ConcreteLink
variable {n h : ℕ} [NeZero (n*h)] (d : Fin 4) (β : ℝ)
local notation "Ξ" => LatticeConfig 2 (n*h)

/-- Arbitrary real continuous probes in separated time windows. There
is no factor for the number of operators or the transverse volume. -/
theorem avg_window_cov (hn : 8 ≤ n) (hh : 2 ≤ h) {a : ℝ} (ha : 0 < a)
    (r s m : ℕ) (htest : AveragedTest d β n h (stepC (a^2/4^r)))
    (F G : C(Ξ, ℝ))
    (hF : InTimes d (fun p => p < (s+1)*h) F)
    (hG : InTimes d (fun p => (s+2^r*m+1)*h ≤ p ∧ p < (n-(s+2^r*m))*h) G) :
    |wilsonExpectation 2 (n*h) β (fun U => F U * G U) -
      wilsonExpectation 2 (n*h) β F * wilsonExpectation 2 (n*h) β G| ≤
      Real.sqrt 2 * Real.exp (-(Real.log (1+a) * m)) * sigmaW β F * sigmaW β G := by
  have hu := select_depth d β (inTimes_fluct β hF) s (2^r*m) 0
    (fun p hp i hi => Nat.sub_eq_zero_of_le (ramp_source hn hh s (2^r*m) p hp i hi))
  have hv := select_depth d β (inTimes_fluct β hG) s (2^r*m) (2^r*m)
    (fun p hp i hi => by
      unfold depth
      rw [ramp_target hn hh (s+2^r*m) p hp.1 hp.2 i hi, Nat.add_sub_cancel_left])
  rw [← micro_sq] at htest
  have he := avg_wilson d β hn hh (micro_pos ha r) htest s (2^r*m) _ _
    (continuous_vacuum d β hn hh _ (fluct_zero β F)) hu hv
  have hb := (mul_le_mul_of_nonneg_right (micro_gain ha r m)
    (abs_nonneg _)).trans he
  rw [fluct_cov, physical_norm, physical_norm] at hb
  rw [← exp_rate ha, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
    mul_comm _ ((1+a)^m)]
  exact hb

end R35.Block
