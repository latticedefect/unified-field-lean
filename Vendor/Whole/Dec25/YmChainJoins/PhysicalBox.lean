import Vendor.Whole.Dec25.YmChainJoins.SliceRatio

/-!
# One box of fixed physical size gives the gap along a family

ym_gap reaches the target from one open statement along OpenAI's family, with nothing asked of their levels: `BoxDoor.FamilyOwnStart` (2026-11-18;
false for groups with several components), `ConnectedStart.FamilyStartConnected`, `PeriodRateConnected.PeriodRateAt`. This file gives the last of
these, at `SU(n + 1)`, from the tree's one-box criterion. It is a sufficient condition for ym_gap's input, not a new route. What differs from
ym_gap's starts: one fixed threshold at one bounded size with no decay asked, and any side `m ≥ 2L₀`.

`PhysicalBox N l β a`: along the filter `l`, at the coupling `β x` and the spacing `a x`, some box of side `L₀ ≥ 2` with
`a L₀ ≤ ℓ` has `boxDefect N (β x) L₀ ≤ u < 1/80`, one `ℓ` and one `u` for the whole family.

* `purity_later`: a purity at one period holds, squared, at every later period.
* **`periodDefect_le_of_box`**: at one lattice, one box gives `2 log Z(m; m³) - log Z(2m; m³) ≤ exp (-(c/(2L₀)) m)`,
  `c = -log (80u)`, on every torus of side `m ≥ 2L₀`: the defect at the torus's own period.
* **`gap_of_physicalBox`**: with `Δ = c/(2ℓ)`, at all large lattices of the family, (i) `SliceRatio` with `exp (-(Δ a))`, a gap `Δ` in
  physical units, and (ii) the own-period defect is at most `exp (-(Δ · period))`, `period = a · side`.

(i) is ym_gap's `TimeDefectRoute.FamilySliceGap` and (ii) its `PeriodRate` (`.lake/ym_gap/YMGap/TimeDefectRoute.lean:128`,
`PeriodRate.lean`), at `SU(n + 1)`, for a general filter in place of `o.fuse`. In ym_gap's own build (ii) alone gives existence with a mass gap at one
group (`PeriodRateConnected.jointExistenceWithGapAt_of_periodRateAt`), and so does (i) with the vanishing of the defect
(`DoorWiring.jointExistenceWithGapAt_of_defect_gap`). Those modules are over OpenAI's `YM.Family` and are not at this pin. ym_gap refutes the
period rate for a group with two components (`not_periodRate`); `SU(n + 1)` is connected.

**`PhysicalBox` is open.** It is stronger than `SmallBox` at each coupling: the side may not outgrow `1/a`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.YmChainJoins

open Filter Topology StatementsV3 RH.TransferOperator RH.OneBox RH.OpenaiLawBridge
open YangMills.SpecialUnitary

/-- A purity at the period `p` holds, squared, at every later period. -/
theorem purity_later {z : ℕ → ℝ} (h : Spectral z) (hz : ∀ n, 0 < z n) {p m : ℕ} (hp : 2 ≤ p) (hpm : p ≤ m) {v : ℝ}
    (hv : v < 1 / 2) (hP : 1 - v ≤ z (2 * p) / z p ^ 2) : (1 - v) ^ 2 * z m ^ 2 ≤ z (2 * m) := by
  obtain ⟨ι, lam, h0, hs⟩ := h
  obtain ⟨i₀, hi0, hi⟩ := exists_top h0 (by omega : p ≠ 0) (hs p hp) (hs (2 * p) (by omega)) (hz p) hv hP
  set t := lam i₀
  have htp : 0 < t ^ p := pow_pos hi0 p
  have hle : ∀ i, lam i ≤ t := fun i => by
    by_cases e : i = i₀
    · rw [e]
    · refine le_of_pow_le_pow_left₀ (n := p) (by omega) hi0.le ((hi i e).trans ?_)
      refine mul_le_of_le_one_left htp.le ?_
      rw [div_le_one (by linarith)]; linarith
  -- `(1 - v) z(p) ≤ t^p`
  have h1 : z (2 * p) ≤ t ^ p * z p := by
    refine hasSum_le (fun i => ?_) (hs (2 * p) (by omega)) ((hs p hp).mul_left (t ^ p))
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (hle i) p) (pow_nonneg (h0 i) p)
  have h2 : (1 - v) * z p ≤ t ^ p := by
    have h3 := (le_div_iff₀ (pow_pos (hz p) 2)).1 hP
    refine le_of_mul_le_mul_right ?_ (hz p)
    calc (1 - v) * z p * z p = (1 - v) * z p ^ 2 := by ring
      _ ≤ _ := h3.trans h1
  -- `z(m) ≤ t^(m-p) z(p)`
  have h4 : z m ≤ t ^ (m - p) * z p := by
    refine hasSum_le (fun i => ?_) (hs m (hp.trans hpm)) ((hs p hp).mul_left (t ^ (m - p)))
    show lam i ^ m ≤ t ^ (m - p) * lam i ^ p
    calc lam i ^ m = lam i ^ (m - p) * lam i ^ p := by rw [← pow_add, Nat.sub_add_cancel hpm]
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (hle i) _) (pow_nonneg (h0 i) p)
  have h5 : t ^ (2 * m) ≤ z (2 * m) := le_hasSum (hs (2 * m) (by omega)) i₀ fun j _ => pow_nonneg (h0 j) _
  have hv0 : 0 ≤ 1 - v := by linarith
  have h6 : (1 - v) * z m ≤ t ^ m := by
    calc (1 - v) * z m ≤ (1 - v) * (t ^ (m - p) * z p) := mul_le_mul_of_nonneg_left h4 hv0
      _ = t ^ (m - p) * ((1 - v) * z p) := by ring
      _ ≤ t ^ (m - p) * t ^ p := mul_le_mul_of_nonneg_left h2 (pow_nonneg hi0.le _)
      _ = t ^ m := by rw [← pow_add, Nat.sub_add_cancel hpm]
  calc (1 - v) ^ 2 * z m ^ 2 = ((1 - v) * z m) ^ 2 := by ring
    _ ≤ (t ^ m) ^ 2 := pow_le_pow_left₀ (mul_nonneg hv0 (hz m).le) h6 2
    _ = t ^ (2 * m) := by rw [← pow_mul, mul_comm]
    _ ≤ _ := h5

/-- `RH.OneBox.Box.purity_cube` with its period named: `P = 2^(k+1) L₀ ≤ L < 2P`. -/
theorem purity_cube_at {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (h : Box Z) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 80)
    (h0 : 1 - u ≤ Z (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / Z L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2) {L : ℕ} (hL : 2 * L₀ ≤ L) :
    ∃ k : ℕ, 2 ^ (k + 1) * L₀ ≤ L ∧ L < 2 ^ (k + 1) * (2 * L₀) ∧ 1 - 1 / 80 * (80 * u) ^ 2 ^ (k + 1) ≤
      Z (2 * (2 ^ (k + 1) * L₀)) L L L / Z (2 ^ (k + 1) * L₀) L L L ^ 2 := by
  have hq : L / (2 * L₀) ≠ 0 := (Nat.div_pos hL (by omega)).ne'
  refine ⟨Nat.log 2 (L / (2 * L₀)), ?_⟩
  set k := Nat.log 2 (L / (2 * L₀)) with hk
  have l1 : 2 ^ k * (2 * L₀) ≤ L := (Nat.le_div_iff_mul_le (by omega)).1 (Nat.pow_log_le_self 2 hq)
  have l2 : L < 2 ^ (k + 1) * (2 * L₀) := (Nat.div_lt_iff_lt_mul (by omega)).1 (Nat.lt_pow_succ_log_self (by norm_num) _)
  have hM : 2 ≤ 2 ^ k * L₀ := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hx0 : 0 ≤ (80 * u) ^ 2 ^ k := by positivity
  have hx1 : (80 * u) ^ 2 ^ k ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
  have hw := h.whole hM (by positivity) (by linarith) (h.scales hL₀ hu0 hu h0 k)
  have e : 2 ^ (k + 1) * L₀ = 2 * (2 ^ k * L₀) := by ring
  have e' : 1 - 1 / 80 * (80 * u) ^ 2 ^ (k + 1) = 1 - 80 * (1 / 80 * (80 * u) ^ 2 ^ k) ^ 2 := by
    rw [pow_succ 2 k, pow_mul]; ring
  refine ⟨by rw [e]; linarith [show 2 ^ k * (2 * L₀) = 2 * (2 ^ k * L₀) by ring], l2, ?_⟩
  rw [e, e']
  refine h.between (2 * (2 ^ k * L₀)) (by omega) (by linarith) ?_ ?_ ?_ hw
  · have : 2 ^ (k + 1) * (2 * L₀) = 2 * (2 * (2 ^ k * L₀)) := by ring
    omega
  · nlinarith
  · nlinarith [sq_nonneg ((80 * u) ^ 2 ^ k)]

/-- **One box gives the defect at the torus's own period, exponentially small in the side.** -/
theorem periodDefect_le_of_box {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 80)
    (hbox : boxDefect N β L₀ ≤ u) {m : ℕ} (hm : 2 * L₀ ≤ m) :
    2 * Real.log (boxZ N β m m m m) - Real.log (boxZ N β (2 * m) m m m) ≤ Real.exp (-(-Real.log (80 * u) / (2 * L₀) * m)) := by
  have h := box_boxZ N hβ
  obtain ⟨k, k1, k2, hk⟩ := purity_cube_at h hL₀ hu0.le hu.le (by unfold boxDefect at hbox; linarith) hm
  have hL0 : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  have h80 : (0 : ℝ) < 80 * u := by positivity
  have hc : Real.log (80 * u) < 0 := Real.log_neg h80 (by linarith)
  set x := (80 * u) ^ 2 ^ (k + 1) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := pow_le_one₀ h80.le (by linarith)
  have hP2 : 2 ≤ 2 ^ (k + 1) * L₀ := hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hpur := purity_later (h.spec m m m) (fun _ => h.pos _ _ _ _) hP2 k1 (by linarith) hk
  have hz := h.pos m m m m
  have hw : 0 < 1 - 1 / 80 * x := by linarith
  have hlog := Real.log_le_log (by positivity) hpur
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at hlog
  have h1 := Real.one_sub_inv_le_log_of_pos hw
  have h2 : (1 - 1 / 80 * x)⁻¹ ≤ 1 + 1 / 40 * x := by
    rw [inv_le_iff_one_le_mul₀ hw]; nlinarith
  -- the exponent
  have h3 : x ≤ Real.exp (-(-Real.log (80 * u) / (2 * L₀) * m)) := by
    rw [hx, ← Real.exp_log h80, ← Real.exp_nat_mul, Real.log_exp]
    refine Real.exp_le_exp.2 ?_
    have h4 : (m : ℝ) / (2 * L₀) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      exact_mod_cast k2.le
    have h5 := mul_le_mul_of_nonneg_left h4 (neg_nonneg.2 hc.le)
    calc ((2 ^ (k + 1) : ℕ) : ℝ) * Real.log (80 * u) = -(-Real.log (80 * u) * ((2 ^ (k + 1) : ℕ) : ℝ)) := by ring
      _ ≤ -(-Real.log (80 * u) * (m / (2 * L₀))) := neg_le_neg h5
      _ = _ := by ring
  push_cast at hlog
  linarith

/-- **One box of bounded physical size along a family**: couplings `β x`, spacings `a x`. -/
def PhysicalBox (N : ℕ) {X : Type*} (l : Filter X) (β a : X → ℝ) : Prop :=
  ∃ ℓ u : ℝ, 0 < ℓ ∧ 0 < u ∧ u < 1 / 80 ∧ ∀ᶠ x in l, ∃ L₀ : ℕ, 2 ≤ L₀ ∧ a x * L₀ ≤ ℓ ∧ boxDefect N (β x) L₀ ≤ u

/-- **The gap along the family from one physical box**, with nothing asked of OpenAI's levels: a gap `Δ` of the transfer spectra in
physical units, and the own-period defect at most `exp (-(Δ · period))`. -/
theorem gap_of_physicalBox {n : ℕ} {X : Type*} {l : Filter X} {β a : X → ℝ} {side : X → YM.Lattice.Side}
    (hβ : ∀ᶠ x in l, 0 ≤ β x) (ha : ∀ᶠ x in l, 0 < a x) (hper : Tendsto (fun x => a x * ((side x : ℕ) : ℝ)) l atTop)
    (h : PhysicalBox (n + 1) l β a) :
    ∃ Δ : ℝ, 0 < Δ ∧ (∀ᶠ x in l, SliceRatio (suGauge n) (β x) (side x) (Real.exp (-(Δ * a x)))) ∧
      ∀ᶠ x in l, 2 * Real.log (YangMills.SliceGaussLaw.periodZ (G := suGauge n) (n := side x) YM.timeAxis (β x) (side x)).re -
        Real.log (YangMills.SliceGaussLaw.periodZ (G := suGauge n) (n := side x) YM.timeAxis (β x) (2 * (side x : ℕ))).re ≤
          Real.exp (-(Δ * (a x * ((side x : ℕ) : ℝ)))) := by
  obtain ⟨ℓ, u, hℓ, hu0, hu, hbox⟩ := h
  have h80 : (0 : ℝ) < 80 * u := by positivity
  have hc : 0 < -Real.log (80 * u) := neg_pos.2 (Real.log_neg h80 (by linarith))
  set c := -Real.log (80 * u) with hcd
  refine ⟨c / (2 * ℓ), by positivity, ?_, ?_⟩
  · filter_upwards [hβ, ha, hper.eventually_ge_atTop (2 * ℓ), hbox] with x hβx hax hpx ⟨L₀, hL₀, hsz, hd⟩
    have hL0 : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
    have hside : 2 * L₀ ≤ (side x : ℕ) := by
      have : a x * (2 * (L₀ : ℝ)) ≤ a x * ((side x : ℕ) : ℝ) := by linarith
      exact_mod_cast le_of_mul_le_mul_left this hax
    refine sliceRatio_of_hasRatio hβx (Real.exp_pos _).le (Real.exp_lt_exp.2 (neg_lt_neg ?_))
      (transfer_hasRatio_of_box hβx hL₀ hu0 hu hd (side x) hside)
    rw [lt_div_iff₀ hL0]
    calc c / (2 * ℓ) * a x * L₀ = c / (2 * ℓ) * (a x * L₀) := by ring
      _ ≤ c / (2 * ℓ) * ℓ := mul_le_mul_of_nonneg_left hsz (by positivity)
      _ = c / 2 := by field_simp
      _ < c := by linarith
  · filter_upwards [hβ, ha, hper.eventually_ge_atTop (2 * ℓ), hbox] with x hβx hax hpx ⟨L₀, hL₀, hsz, hd⟩
    have hL0 : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
    have hside : 2 * L₀ ≤ (side x : ℕ) := by
      have : a x * (2 * (L₀ : ℝ)) ≤ a x * ((side x : ℕ) : ℝ) := by linarith
      exact_mod_cast le_of_mul_le_mul_left this hax
    have hpos : 0 < (side x : ℕ) := (side x).pos
    rw [periodZ_re _ hpos, periodZ_re _ (by omega)]
    refine (periodDefect_le_of_box hβx hL₀ hu0 hu hd hside).trans (Real.exp_le_exp.2 (neg_le_neg ?_))
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    rw [le_div_iff₀ (by positivity)]
    calc c / (2 * ℓ) * a x * (2 * L₀) = c / (2 * ℓ) * (2 * (a x * L₀)) := by ring
      _ ≤ c / (2 * ℓ) * (2 * ℓ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = c := by field_simp

/-- The own-period defect tends to zero along the family: ym_gap's `PeriodDefectAt`, the second input of
`jointExistenceWithGapAt_of_defect_gap`. -/
theorem periodDefect_small_of_physicalBox {n : ℕ} {X : Type*} {l : Filter X} {β a : X → ℝ} {side : X → YM.Lattice.Side}
    (hβ : ∀ᶠ x in l, 0 ≤ β x) (ha : ∀ᶠ x in l, 0 < a x) (hper : Tendsto (fun x => a x * ((side x : ℕ) : ℝ)) l atTop)
    (h : PhysicalBox (n + 1) l β a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, 2 * Real.log (YangMills.SliceGaussLaw.periodZ (G := suGauge n) (n := side x) YM.timeAxis (β x) (side x)).re -
        Real.log (YangMills.SliceGaussLaw.periodZ (G := suGauge n) (n := side x) YM.timeAxis (β x) (2 * (side x : ℕ))).re < ε := by
  obtain ⟨Δ, hΔ, -, h2⟩ := gap_of_physicalBox hβ ha hper h
  have ht : Tendsto (fun x => Real.exp (-(Δ * (a x * ((side x : ℕ) : ℝ))))) l (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hper.const_mul_atTop hΔ)
  filter_upwards [h2, ht.eventually (gt_mem_nhds hε)] with x hx hx'
  exact hx.trans_lt hx'

/-- A physical box contains the box of link 5 at each of its couplings. -/
theorem PhysicalBox.smallBox {N : ℕ} {X : Type*} {l : Filter X} {β a : X → ℝ} (h : PhysicalBox N l β a) :
    ∀ᶠ x in l, SmallBox N (β x) := by
  obtain ⟨ℓ, u, -, -, hu, h⟩ := h
  filter_upwards [h] with x ⟨L₀, hL₀, _, hd⟩
  exact ⟨L₀, hL₀, hd.trans_lt hu⟩

end RH.YmChainJoins

#print axioms RH.YmChainJoins.purity_later
#print axioms RH.YmChainJoins.periodDefect_le_of_box
#print axioms RH.YmChainJoins.gap_of_physicalBox
#print axioms RH.YmChainJoins.periodDefect_small_of_physicalBox
