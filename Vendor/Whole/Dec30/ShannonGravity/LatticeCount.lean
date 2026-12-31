import Vendor.Whole.Dec30.ShannonGravity.StateCount
import Vendor.Whole.Dec30.HermiteJoin.MellinBridge
import Vendor.Whole.Dec30.HermiteJoin.Cold

/-!
# The packing lattices count the hole's states: only the number of fields matters, and `E₈` and Leech are theories of 8 and 24

Tom, 2026-12-30: "we have the spehre packing connnceting this is known e8 is used for compression".

The tree has the free fields on a charge lattice as a theory: `RH.HermiteJoin.twinZ Γ β = Σ e^{−2πβ Δ(x)}`, `Δ(x) = ‖x‖²/2`, with the crossing `Ẑ(1/β) = β⁴ Ẑ(β)` on `E₈` and `β¹²` on Leech. Its states are a
vector of the lattice and the numbers of quanta of `n` fields (`theoryE`).

* **`theory_counts`**: for any system with `t log Z(t) → c π²/6`, the logarithm of the number of pairs of states, one way up to `6M⁴/c` and the other up to `6(M⁴ − J²)/c`, is a quarter of the
  area up to a factor `1 ± ε`, for all large `M` at every spin at once. Of the theory only `c` enters.
* **`tendsto_twin`**: a lattice whose partition function has a crossing adds nothing at this order, `t log Ẑ(t/2π) → 0`. **`lattice_cardy`**: so the states of `n` fields on such a lattice up to the
  energy `N` number `e^{2π√(nN/6)}` to leading order.
* **`e8_counts`** (`c = 8`), **`leech_counts`** (`c = 24`): both theories count the hole's states. `leech_levels`: for Leech the two levels are `M⁴/4` and `(M⁴ − J²)/4`.

**What it teaches.** At leading order the area does not see the lattice, the densest packing included: it sees the number of fields. What a lattice decides (its shortest vectors, its kissing number) is in the
corrections, which are not computed here.

**What it is not.** Nothing derives any of these theories from gravity, and the levels are put in as in `StateCount.lean`. Nothing here is about `E₈` as a quantiser: no theorem on its mean squared error has been
found in the tree (searched as quantizer, second moment, rate–distortion, covering radius, shaping gain), and the optimality of the packing does not give it.

**Triviality check.** `tendsto_twin` is `log β` against `1/β`. The join is that the tree's `twinZ`, built for the packing bound, is a partition function whose states can be counted.

Used by name: `twinZ`, `dimOf`, `twinZ_leech_crossing` (`Twin.lean`), `twinZ_e8_crossing` (`MellinBridge.lean`), the summability of `Cold.lean`; `tendsto_log_count`, `hasSum_engC`, `area_eq_levels`
(`StateCount.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.StateCount

open Filter Topology RH.FabricEntropy RH.HermiteJoin RH.GravityLaw.RootIILimit.Planck

/-! ## 1. Any theory with the right number of fields -/

theorem count_mono {S : Type*} {E : S → ℝ} (h : System E) {N N' : ℝ} (hN : N ≤ N') : count E N ≤ count E N' :=
  Set.ncard_le_ncard (fun _ hs => le_trans hs hN) (finite_upTo h N')

/-- One level, with a constant for the small energies. -/
theorem log_count_near {S : Type*} {E : S → ℝ} (h : System E) {c : ℝ} (hc : 0 < c) (hZ : Tendsto (fun t => t * Real.log (Zt E t)) (𝓝[>] 0) (𝓝 (c * (Real.pi ^ 2 / 6))))
    {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℝ, 0 ≤ N → |Real.log (count E (N / c)) - 2 * Real.pi * √(N / 6)| ≤ δ * (2 * Real.pi * √(N / 6)) + C := by
  have hp := Real.pi_pos
  have h6 : 0 < √(1 / 6 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hsc := Real.sqrt_pos.2 hc
  have hlim := tendsto_log_count h (by positivity) hZ
  have e1 : 2 * √(c * (Real.pi ^ 2 / 6)) = 2 * Real.pi * √(1 / 6) * √c := by
    rw [show c * (Real.pi ^ 2 / 6) = Real.pi ^ 2 * ((1 / 6) * c) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le, Real.sqrt_mul (by norm_num)]; ring
  rw [e1] at hlim
  have hd : 0 < δ * (2 * Real.pi * √(1 / 6) * √c) := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (((tendsto_order.1 hlim).1 _ (sub_lt_self _ hd)).and (((tendsto_order.1 hlim).2 _ (lt_add_of_pos_right _ hd)).and (eventually_gt_atTop 0)))
  refine ⟨Real.log (count E (max N₀ 0)) + 2 * Real.pi * √(c * max N₀ 0 / 6), add_nonneg (log_count_nonneg h _) (by positivity), fun N hN => ?_⟩
  have e2 : 2 * Real.pi * √(N / 6) = 2 * Real.pi * √(1 / 6) * √c * √(N / c) := by
    rw [mul_assoc _ (√c), ← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne', mul_assoc _ (√(1 / 6)), ← Real.sqrt_mul (by norm_num)]
    congr 2; ring
  have hC : 0 ≤ Real.log (count E (max N₀ 0)) + 2 * Real.pi * √(c * max N₀ 0 / 6) := add_nonneg (log_count_nonneg h _) (by positivity)
  rcases le_total N₀ (N / c) with h2 | h2
  · obtain ⟨h3, h4, h5⟩ := hN₀ _ h2
    have hs := Real.sqrt_pos.2 h5
    rw [lt_div_iff₀ hs] at h3
    rw [div_lt_iff₀ hs] at h4
    rw [e2]
    refine le_trans (abs_le.2 ⟨?_, ?_⟩) (le_add_of_nonneg_right hC)
    · linarith
    · linarith
  · have h3 := log_count_nonneg h (N / c)
    have h4 : Real.log (count E (N / c)) ≤ Real.log (count E (max N₀ 0)) := by
      refine Real.log_le_log (by exact_mod_cast one_le_count h (div_nonneg hN hc.le)) ?_
      exact_mod_cast count_mono h (h2.trans (le_max_left _ _))
    have h5 : 2 * Real.pi * √(N / 6) ≤ 2 * Real.pi * √(c * max N₀ 0 / 6) := by
      have : N ≤ c * max N₀ 0 := by
        have := (div_le_iff₀' hc).1 (h2.trans (le_max_left N₀ 0))
        exact this
      gcongr
    have h6 : 0 ≤ δ * (2 * Real.pi * √(N / 6)) := by positivity
    have h7 : 0 ≤ 2 * Real.pi * √(N / 6) := by positivity
    have h8 : 0 ≤ Real.log (count E (max N₀ 0)) := log_count_nonneg h _
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Any theory with `c` fields' worth of growth counts the hole's states**: `log` of the number of pairs of states, one way up to `6M⁴/c` and the other up to `6(M⁴ − J²)/c`, is `A/4` up to `ε A/4`, for all large
`M` and every spin at once. -/
theorem theory_counts {S : Type*} {E : S → ℝ} (h : System E) {c : ℝ} (hc : 0 < c) (hZ : Tendsto (fun t => t * Real.log (Zt E t)) (𝓝[>] 0) (𝓝 (c * (Real.pi ^ 2 / 6)))) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M a : ℝ, M₀ ≤ M → 0 ≤ a → a ≤ M →
      |Real.log ((count E (upLevel M / c) * count E (dnLevel M a / c) : ℕ) : ℝ) - area M a / 4| ≤ ε * (area M a / 4) := by
  have hp := Real.pi_pos
  obtain ⟨C, hC0, hC⟩ := log_count_near h hc hZ (half_pos hε)
  refine ⟨1 + 2 * C / ε, by positivity, fun M a hM h0 h1 => ?_⟩
  have hx : 0 ≤ 2 * C / ε := by positivity
  have hM1 : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have u0 : 0 ≤ upLevel M := by unfold upLevel; positivity
  have d0 := dnLevel_nonneg hM0 h0 h1
  have k1 := abs_le.1 (hC _ u0)
  have k2 := abs_le.1 (hC _ d0)
  have k3 := two_pi_sq_le (a := a) hM0
  have c1 : (count E (upLevel M / c) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (one_le_count h (div_nonneg u0 hc.le)))
  have c2 : (count E (dnLevel M a / c) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.one_le_iff_ne_zero.1 (one_le_count h (div_nonneg d0 hc.le)))
  rw [Nat.cast_mul, Real.log_mul c1 c2, area_eq_levels hM0 h0 h1]
  have k4 : 2 * C ≤ ε / 2 * (2 * Real.pi * M ^ 2) := by
    have k5 : 2 * C / ε ≤ M := by linarith
    rw [div_le_iff₀ hε] at k5
    have k7 : M * ε ≤ Real.pi * M ^ 2 * ε := by
      refine mul_le_mul_of_nonneg_right ?_ hε.le
      nlinarith [Real.pi_gt_three, sq_nonneg M]
    linarith
  have k8 : ε / 2 * (2 * Real.pi * M ^ 2) ≤ ε / 2 * (2 * Real.pi * √(upLevel M / 6) + 2 * Real.pi * √(dnLevel M a / 6)) := by gcongr
  exact abs_le.2 ⟨by linarith [k1.1, k2.1], by linarith [k1.2, k2.2]⟩

/-! ## 2. The fields on a lattice -/

section lattice

variable {n : ℕ} (Γ : Submodule ℤ (EuclideanSpace ℝ (Fin n))) [DiscreteTopology Γ] [IsZLattice ℝ Γ]

/-- The energy of a state of the `n` fields on the lattice `Γ`: a vector of the lattice and the numbers of quanta. -/
def theoryE (p : Γ × (Fin n → ℕ →₀ ℕ)) : ℝ := dimOf (p.1 : EuclideanSpace ℝ (Fin n)) + engC n p.2

theorem hasSum_twin {β : ℝ} (hβ : 0 < β) : HasSum (fun x : Γ => Real.exp (-(2 * Real.pi * β) * dimOf (x : EuclideanSpace ℝ (Fin n)))) (twinZ Γ β) := by
  refine Summable.hasSum ((summable_gauss Γ (a := Real.pi * β) (by have := Real.pi_pos; positivity)).congr fun x => ?_)
  unfold dimOf
  congr 1; ring

theorem one_le_twin {β : ℝ} (hβ : 0 < β) : 1 ≤ twinZ Γ β := by
  have h := (hasSum_twin Γ hβ).summable.le_tsum 0 fun _ _ => (Real.exp_pos _).le
  rw [(hasSum_twin Γ hβ).tsum_eq] at h
  simpa [dimOf] using h

theorem twin_anti {β β' : ℝ} (hβ : 0 < β) (h : β ≤ β') : twinZ Γ β' ≤ twinZ Γ β := by
  refine hasSum_le (fun x => Real.exp_le_exp.2 ?_) (hasSum_twin Γ (hβ.trans_le h)) (hasSum_twin Γ hβ)
  have h1 : 0 ≤ dimOf (x : EuclideanSpace ℝ (Fin n)) := by unfold dimOf; positivity
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by have := Real.pi_pos; positivity : 0 ≤ 2 * Real.pi)) h1
  linarith

/-- **A lattice with a crossing adds nothing at leading order.** -/
theorem tendsto_twin {k : ℕ} (hcr : ∀ β : ℝ, 0 < β → twinZ Γ (1 / β) = β ^ k * twinZ Γ β) : Tendsto (fun t => t * Real.log (twinZ Γ (t / (2 * Real.pi)))) (𝓝[>] 0) (𝓝 0) := by
  have h2p : 0 < 2 * Real.pi := by have := Real.pi_pos; positivity
  have up : Tendsto (fun t : ℝ => t * Real.log (twinZ Γ 1) - k * (t * Real.log t - t * Real.log (2 * Real.pi))) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun t : ℝ => t * Real.log (twinZ Γ 1) - k * (t * Real.log t - t * Real.log (2 * Real.pi)) := by
      have := Real.continuous_mul_log
      fun_prop
    have h0 := c.tendsto 0
    simp only [zero_mul, sub_self, mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact mul_nonneg ht.le (Real.log_nonneg (one_le_twin Γ (div_pos ht h2p)))
  · filter_upwards [Ioo_mem_nhdsGT h2p] with t ht
    have hb : 0 < t / (2 * Real.pi) := div_pos ht.1 h2p
    have hb1 : t / (2 * Real.pi) ≤ 1 := (div_le_one h2p).2 ht.2.le
    have z0 : 0 < twinZ Γ (t / (2 * Real.pi)) := one_pos.trans_le (one_le_twin Γ hb)
    have h1 : (t / (2 * Real.pi)) ^ k * twinZ Γ (t / (2 * Real.pi)) ≤ twinZ Γ 1 := by
      rw [← hcr _ hb]
      exact twin_anti Γ one_pos (by rw [le_div_iff₀ hb]; linarith)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_mul (pow_pos hb k).ne' z0.ne', Real.log_pow, Real.log_div ht.1.ne' h2p.ne'] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 ht.1.le
    linarith

theorem hasSum_theory {t : ℝ} (ht : 0 < t) : HasSum (fun p => Real.exp (-(t * theoryE Γ p))) (twinZ Γ (t / (2 * Real.pi)) * Zt eng t ^ n) := by
  have hp := Real.pi_pos
  have h1 := hasSum_twin Γ (β := t / (2 * Real.pi)) (by positivity)
  have h2 := hasSum_engC n ht
  have h3 := h1.mul h2 (h1.summable.mul_of_nonneg h2.summable (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le)
  refine h3.congr_fun fun p => ?_
  rw [← Real.exp_add, theoryE]
  congr 1
  field_simp
  ring

theorem system_theory : System (theoryE Γ) where
  vac := ⟨(0, fun _ => 0), by simp [theoryE, dimOf, engC, eng]⟩
  nonneg p := add_nonneg (by unfold dimOf; positivity) (Finset.sum_nonneg fun i _ => eng_nonneg _)
  summable _ ht := (hasSum_theory Γ ht).summable

theorem tendsto_theory {k : ℕ} (hcr : ∀ β : ℝ, 0 < β → twinZ Γ (1 / β) = β ^ k * twinZ Γ β) :
    Tendsto (fun t => t * Real.log (Zt (theoryE Γ) t)) (𝓝[>] 0) (𝓝 (n * (Real.pi ^ 2 / 6))) := by
  have h := (tendsto_twin Γ hcr).add (tendsto_engC n)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have z1 : 0 < twinZ Γ (t / (2 * Real.pi)) := one_pos.trans_le (one_le_twin Γ (by have := Real.pi_pos; positivity))
  have z2 : 0 < Zt eng t ^ n := by rw [Zt_eng ht]; positivity
  have e1 : Zt (theoryE Γ) t = twinZ Γ (t / (2 * Real.pi)) * Zt eng t ^ n := (hasSum_theory Γ ht).tsum_eq
  have e2 : Zt (engC n) t = Zt eng t ^ n := (hasSum_engC n ht).tsum_eq
  rw [e1, e2, Real.log_mul z1.ne' z2.ne', mul_add]

/-- **Cardy's formula for the fields on a lattice with a crossing**: `log (count N)/√N → 2π√(n/6)`. -/
theorem lattice_cardy (hn : 0 < n) {k : ℕ} (hcr : ∀ β : ℝ, 0 < β → twinZ Γ (1 / β) = β ^ k * twinZ Γ β) :
    Tendsto (fun N => Real.log (count (theoryE Γ) N) / √N) atTop (𝓝 (2 * Real.pi * √(n / 6))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  have h := tendsto_log_count (system_theory Γ) (by positivity) (tendsto_theory Γ hcr)
  rwa [show (n : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 * (n / 6) by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hp.le, ← mul_assoc] at h

end lattice

/-! ## 3. `E₈` and Leech -/

/-- **The theory on `E₈` counts the hole's states**, one way up to `6M⁴/8` and the other up to `6(M⁴ − J²)/8`. -/
theorem e8_counts {ε : ℝ} (hε : 0 < ε) : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M a : ℝ, M₀ ≤ M → 0 ≤ a → a ≤ M →
    |Real.log ((count (theoryE SPPort.E8Lattice) (upLevel M / 8) * count (theoryE SPPort.E8Lattice) (dnLevel M a / 8) : ℕ) : ℝ) - area M a / 4| ≤ ε * (area M a / 4) := by
  have h := tendsto_theory SPPort.E8Lattice fun β hβ => twinZ_e8_crossing hβ
  exact theory_counts (system_theory SPPort.E8Lattice) (by norm_num) (by exact_mod_cast h) hε

/-- For Leech the two levels are `M⁴/4` and `(M⁴ − J²)/4`. -/
theorem leech_levels (M a : ℝ) : upLevel M / 24 = M ^ 4 / 4 ∧ dnLevel M a / 24 = (M ^ 4 - angMom M a ^ 2) / 4 := by
  unfold upLevel dnLevel
  constructor <;> ring

/-- **The theory on the Leech lattice counts the hole's states**, one way up to `M⁴/4` and the other up to `(M⁴ − J²)/4`. -/
theorem leech_counts {ε : ℝ} (hε : 0 < ε) : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ M a : ℝ, M₀ ≤ M → 0 ≤ a → a ≤ M →
    |Real.log ((count (theoryE SPPort.SpherePacking.Dim24.LeechLattice) (M ^ 4 / 4) *
      count (theoryE SPPort.SpherePacking.Dim24.LeechLattice) ((M ^ 4 - angMom M a ^ 2) / 4) : ℕ) : ℝ) - area M a / 4| ≤ ε * (area M a / 4) := by
  have h := tendsto_theory SPPort.SpherePacking.Dim24.LeechLattice fun β hβ => twinZ_leech_crossing hβ
  obtain ⟨M₀, h0, h1⟩ := theory_counts (system_theory SPPort.SpherePacking.Dim24.LeechLattice) (c := 24) (by norm_num) (by exact_mod_cast h) hε
  refine ⟨M₀, h0, fun M a h2 h3 h4 => ?_⟩
  have := h1 M a h2 h3 h4
  rwa [(leech_levels M a).1, (leech_levels M a).2] at this

end RH.StateCount
