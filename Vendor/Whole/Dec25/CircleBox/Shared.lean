import Vendor.Whole.Dec23.OneBox.OneBox
import Vendor.Whole.Dec24.TransferCluster.VacuumCluster
import Vendor.Whole.Dec25.CircleBox.Physical

/-!
# One theorem with the Yang–Mills box and the circle of tables as instances

* `ratio_of_ladder`: a family of operators' eigenvalues, indexed by anything (a side, a number of points), with one `x < 1` and one
  `c` such that every member has some time `n ≥ 2` with `c (1 + x^n) ≤ 1` and purity at least `1 - c x^n`: every member has the ratio `x`.
  Yang–Mills: `ym_ratio`, `ym_uniformGap`, the statement of `RH.OneBox.uniformGap_of_smallBox`, with the purity from `Box.purity_cube`.
  The circle: `circle_ladder`, the purity from `TwoWay.purity`; the ratio is `TwoWay.ratio`.
* `ym_twoWay`: with two sides held fixed the periodic box of 4D `SU(N)` is a `TwoWay`, in the time and one side, as the circle is in the
  time and the number of tables. `ym_slab`: so one box `t × a × b × c` with `1 - Z(2t, 2a, b, c)/Z(t, a, b, c)⁴ ≤ u < 1/20` gives one
  ratio at every longer side `a' ≥ a`. This is weaker than `UniformGap` (two sides stay fixed) and needs no box of equal sides.
* `factorises_steps`: a family of correlations that decay at one rate **per step**, with a spacing that tends to `0`, and a bound uniform
  in time like `UniformTime`, becomes a product. `ym_uniformTime_trivial`: so at any coupling where `UniformGap N β` holds, the matched
  statement of `UniformTime` on the Yang–Mills lattice forces every connected correlation of slice observables to tend to `0`. This is
  the Yang–Mills form of `factorises_of_gap_top`: the uniform gap in lattice units and a continuum limit with something in it exclude
  each other at a fixed coupling. With the spacing held fixed the uniform-time bound is empty: times below one step contain only `0`.

Used by name: `RH.OneBox.Box.purity_cube`, `box_boxZ`, `boxZ_cube`, `hasRatio_of_eigenbasis`, `hasSum_eigenvalues`;
`RH.TransferCluster.uniformGap_cluster`; `TwoWay.purity`, `TwoWay.ratio`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleBox

open RH.OneBox RH.TransferOperator RH.TransferCluster StatementsV3 MeasureTheory Filter

open scoped Topology

/-! ## 1. The abstract statement -/

/-- **One ladder of purities gives one ratio for a whole family.** -/
theorem ratio_of_ladder {X : Type*} {ι : X → Type*} (lam : ∀ L, ι L → ℝ) (Z : X → ℕ → ℝ) (h0 : ∀ L i, 0 ≤ lam L i)
    (hs : ∀ L n, 2 ≤ n → HasSum (fun i => lam L i ^ n) (Z L n)) (hpos : ∀ L n, 2 ≤ n → 0 < Z L n) {x c : ℝ} (hx0 : 0 < x)
    (hx1 : x < 1) (H : ∀ L, ∃ n, 2 ≤ n ∧ c * (1 + x ^ n) ≤ 1 ∧ 1 - c * x ^ n ≤ Z L (2 * n) / Z L n ^ 2) (L : X) :
    ∃ i₀, 0 < lam L i₀ ∧ ∀ i, i ≠ i₀ → lam L i ≤ x * lam L i₀ := by
  obtain ⟨n, hn, hc, hP⟩ := H L
  exact ratio_of_purity (h0 L) (by omega) (hs L n hn) (hs L (2 * n) (by omega)) (hpos L n hn) hx0 hx1 hc hP

/-! ## 2. Yang–Mills -/

/-- `x ^ n` for the rate `x = e^{log y / t}` at the times `n = m t`. -/
theorem rate_pow {y : ℝ} (hy : 0 < y) {t : ℕ} (ht : 0 < t) (m : ℕ) : Real.exp (Real.log y / t) ^ (m * t) = y ^ m := by
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  rw [← Real.exp_nat_mul]
  push_cast
  rw [show (m : ℝ) * t * (Real.log y / t) = (m : ℝ) * Real.log y by field_simp, Real.exp_nat_mul, Real.exp_log hy]

theorem rate_lt_one {y : ℝ} (hy : 0 < y) (hy1 : y < 1) {t : ℕ} (ht : 0 < t) : Real.exp (Real.log y / t) < 1 :=
  Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (Real.log_neg hy hy1) (by exact_mod_cast ht))

/-- The Yang–Mills ratio from the abstract statement: the family is the sides `L ≥ 2L₀`. -/
theorem ym_ratio {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 80)
    (hbox : boxDefect N β L₀ ≤ u) (L : ℕ) [NeZero L] (hL : 2 * L₀ ≤ L) :
    HasRatio (transfer N L β) (Real.exp (Real.log (80 * u) / L₀)) := by
  have hnz : ∀ L : {L : ℕ // 2 * L₀ ≤ L}, NeZero L.1 := fun L => ⟨by have := L.2; omega⟩
  choose ι hι e lam he hs using fun L : {L : ℕ // 2 * L₀ ≤ L} =>
    haveI := hnz L; hasSum_eigenvalues (sliceHaar N L.1) (K := transferKernel N L.1 β) (transferKernel_symm β)
  have hnn : ∀ L i, 0 ≤ lam L i := fun L i => by
    have := hnz L
    have h : 0 ≤ inner ℝ (e L i) (kerOp (sliceHaar N L.1) (transferKernel N L.1 β) (e L i)) := transfer_nonneg N L.1 hβ (e L i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, (e L).orthonormal.1 i] at h
    simpa using h
  have hZ : ∀ L m, 2 ≤ m → HasSum (fun i => lam L i ^ m) (boxZ N β m L.1 L.1 L.1) := fun L m hm => by
    have := hnz L
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [← boxZ_cube N L.1 β (j + 2)]
    exact hs L j
  obtain ⟨i₀, h1, h2⟩ := ratio_of_ladder lam (fun L n => boxZ N β n L.1 L.1 L.1) hnn hZ (fun _ _ _ => siteZ_pos _ β)
    (x := Real.exp (Real.log (80 * u) / L₀)) (c := 1 / 80) (Real.exp_pos _)
    (rate_lt_one (by linarith) (by linarith) (by omega)) (fun L => by
      obtain ⟨k, hk⟩ := (box_boxZ N hβ).purity_cube hL₀ hu0.le hu.le (by unfold boxDefect at hbox; linarith) L.2
      refine ⟨2 ^ (k + 1) * L₀, hL₀.trans (Nat.le_mul_of_pos_left _ (by positivity)), ?_⟩
      rw [rate_pow (by linarith) (by omega)]
      have : (80 * u) ^ 2 ^ (k + 1) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      exact ⟨by linarith, hk⟩) ⟨L, hL⟩
  exact hasRatio_of_eigenbasis (e ⟨L, hL⟩) (transfer_symm N L β) (he ⟨L, hL⟩) (hnn _) h1 (Real.exp_pos _).le h2

/-- **The statement of `RH.OneBox.uniformGap_of_smallBox`, from the abstract one.** -/
theorem ym_uniformGap {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (h : SmallBox N β) : UniformGap N β := by
  obtain ⟨L₀, hL₀, hbox⟩ := h
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hbox (by norm_num : (0 : ℝ) < 1 / 80))
  have hu0 : 0 < u := (le_max_right _ _).trans_lt hu1
  have hL₀' : (0 : ℝ) < L₀ := by exact_mod_cast (by omega : 0 < L₀)
  refine ⟨-(Real.log (80 * u) / L₀), neg_pos.2 (div_neg_of_neg_of_pos (Real.log_neg (by linarith) (by linarith)) hL₀'), 2 * L₀,
    fun L _ hL => ?_⟩
  rw [neg_neg]
  exact ym_ratio hβ hL₀ hu0 hu2 ((le_max_left _ _).trans hu1.le) L hL

/-- **A box with exchangeable directions is a `TwoWay` in the time and one side.** -/
theorem box_twoWay {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (h : Box Z) (b c : ℕ) : TwoWay fun t a => Z t a b c where
  pos _ _ _ _ := h.pos _ _ _ _
  time a _ := h.spec a b c
  space t _ := by
    obtain ⟨ι, lam, -, hs⟩ := h.spec t b c
    exact ⟨ι, lam, fun a ha => by rw [h.swap₁ t a]; exact hs a ha⟩

theorem ym_twoWay (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (b c : ℕ) : TwoWay fun t a => boxZ N β t a b c := box_twoWay (box_boxZ N hβ) b c

/-- **The theorem of the circle, on the Yang–Mills slab**: two sides `b, c` held fixed, one box `t × a`, every side `a' ≥ a`. -/
theorem ym_slab {N : ℕ} {β : ℝ} (hβ : 0 ≤ β) (b c : ℕ) {t a : ℕ} (ht : 2 ≤ t) (ha : 2 ≤ a) (he : Even a) {u : ℝ} (hu0 : 0 < u)
    (hu : u < 1 / 20) (hD : 1 - boxZ N β (2 * t) (2 * a) b c / boxZ N β t a b c ^ 4 ≤ u) {a' : ℕ} (ha' : a ≤ a') :
    ∃ (ι : Type) (lam : ι → ℝ), (∀ i, 0 ≤ lam i) ∧ (∀ n, 2 ≤ n → HasSum (fun i => lam i ^ n) (boxZ N β n a' b c)) ∧
      ∃ i₀, 0 < lam i₀ ∧ ∀ i, i ≠ i₀ → lam i ≤ Real.exp (Real.log (5 * u) / t) * lam i₀ := by
  obtain ⟨ι, lam, h0, hs⟩ := (box_boxZ N hβ).spec a' b c
  exact ⟨ι, lam, h0, hs, (ym_twoWay N hβ b c).ratio ht ha he hu0 hu hD ha' h0 hs⟩

/-! ## 3. The circle -/

/-- **The circle's instance of the abstract statement**: the family is the circles of `M ≥ N` tables, the time step is `t/2`. -/
theorem circle_ladder {κ : Type*} (T : ManyPoints.WaveSystem κ) {ε t : ℝ} (hε : 0 ≤ ε) (ht : 0 < t) (H : SpaceSpectral T ε)
    {N : ℕ} (hN : 2 ≤ N) (he : Even N) {u : ℝ} (hu0 : 0 < u) (hu : u < 1 / 20) (hD : circleBox T ε t N ≤ u)
    (M : {M : ℕ // N ≤ M}) : ∃ i₀ : ℕ, haveI : NeZero M.1 := ⟨by have := M.2; omega⟩
      ∀ i, i ≠ i₀ → Real.exp (-(t / 2 * ManyPoints.lamN T M.1 i ε)) ≤
        Real.exp (Real.log (5 * u) / (2 : ℕ)) * Real.exp (-(t / 2 * ManyPoints.lamN T M.1 i₀ ε)) := by
  have hnz : ∀ M : {M : ℕ // N ≤ M}, NeZero M.1 := fun M => ⟨by have := M.2; omega⟩
  have ht2 : 0 < t / 2 := by linarith
  have hW := circle_twoWay T hε ht2 H
  have hD' : boxTwo (fun n N => circleZ T ε (n * (t / 2)) N) 2 N ≤ u := by
    refine le_trans (le_of_eq ?_) hD
    unfold boxTwo circleBox
    push_cast
    rw [show (4 : ℝ) * (t / 2) = 2 * t by ring, show (2 : ℝ) * (t / 2) = t by ring]
  obtain ⟨i₀, -, h2⟩ := ratio_of_ladder (X := {M : ℕ // N ≤ M}) (ι := fun _ => ℕ)
    (fun M i => haveI := hnz M; Real.exp (-(t / 2 * ManyPoints.lamN T M.1 i ε))) (fun M n => circleZ T ε (n * (t / 2)) M.1)
    (fun _ _ => (Real.exp_pos _).le) (fun M n hn => haveI := hnz M; hasSum_pow T M.1 hε ht2 hn)
    (fun M n hn => hW.pos n M.1 hn (hN.trans M.2)) (x := Real.exp (Real.log (5 * u) / (2 : ℕ))) (c := 3 / 5) (Real.exp_pos _)
    (rate_lt_one (by linarith) (by linarith) two_pos) (fun M => by
      obtain ⟨k, hk⟩ := hW.purity le_rfl hN he hu0.le hu.le hD' M.2
      have hy1 : (5 * u) ^ 2 ^ k ≤ 1 / 4 :=
        (pow_le_of_le_one (by positivity) (by linarith) (by positivity)).trans (by linarith)
      refine ⟨2 ^ k * 2, Nat.le_mul_of_pos_left _ (by positivity), ?_⟩
      rw [rate_pow (by linarith) two_pos]
      exact ⟨by linarith, hk⟩) M
  exact ⟨i₀, h2⟩

/-! ## 4. The uniform-time bound on the Yang–Mills lattice -/

/-- **Decay at one rate per step, a spacing that tends to `0` and a uniform bound in time leave a product.** -/
theorem factorises_steps {C : ℕ → ℕ → ℝ} {m s : ℕ → ℝ} {δ B : ℝ} (hδ : 0 < δ) (hC : ∀ n k, |C n k - m n| ≤ Real.exp (-δ * k) * B)
    (hs0 : ∀ n, 0 < s n) (hs : Tendsto s atTop (𝓝 0))
    (HT : ∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧ ∀ n k : ℕ, k * s n ≤ τ → |C n k - C n 0| ≤ η) :
    Tendsto (fun n => C n 0 - m n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨τ, hτ, h1⟩ := HT (η / 2) (half_pos hη)
  have h2 : Tendsto (fun n => ⌊τ / s n⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Tendsto.const_mul_atTop hτ (tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.2 ⟨hs, Eventually.of_forall hs0⟩)))
  have h3 : Tendsto (fun k : ℕ => Real.exp (-δ * k) * B) atTop (𝓝 0) := by
    have : Tendsto (fun k : ℕ => Real.exp (-(δ * k))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hδ)
    simpa [neg_mul] using this.mul_const B
  filter_upwards [(h3.comp h2).eventually (gt_mem_nhds (half_pos hη))] with n hn
  have h4 := h1 n ⌊τ / s n⌋₊ ((le_div_iff₀ (hs0 n)).1 (Nat.floor_le (div_pos hτ (hs0 n)).le))
  have h5 := hC n ⌊τ / s n⌋₊
  rw [Function.comp_apply] at hn
  rw [Real.dist_eq, sub_zero]
  have h6 := abs_sub_le (C n 0) (C n ⌊τ / s n⌋₊) (m n)
  rw [abs_sub_comm (C n 0) (C n _)] at h6
  linarith

/-- **At a coupling with the uniform gap, the uniform-time bound makes the Yang–Mills lattices trivial.** Take any sides `L n ≥ L₀`,
spacings `s n → 0` and slice observables bounded by `B`. If their vacuum correlations are continuous at time `0` uniformly in `n`, the
time of `k` steps being `k s_n`, the connected correlations at time `0` tend to `0`. -/
theorem ym_uniformTime_trivial {N : ℕ} {β : ℝ} (h : UniformGap N β) : ∃ L₀ : ℕ, ∀ (L : ℕ → ℕ) [∀ n, NeZero (L n)], (∀ n, L₀ ≤ L n) →
    ∃ (lam : ℕ → ℝ) (ω : ∀ n, C(SliceConfig N (L n), ℝ)),
      (∀ n, 0 < lam n ∧ act (sliceHaar N (L n)) (transferKernel N (L n) β) (ω n) = lam n • ω n ∧
        ∫ U, ω n U * ω n U ∂sliceHaar N (L n) = 1) ∧
      ∀ (a b : ∀ n, C(SliceConfig N (L n), ℝ)) (B : ℝ) (s : ℕ → ℝ), (∀ n, ‖a n‖ ≤ B) → (∀ n, ‖b n‖ ≤ B) → (∀ n, 0 < s n) →
        Tendsto s atTop (𝓝 0) →
        (∀ η : ℝ, 0 < η → ∃ τ : ℝ, 0 < τ ∧ ∀ n k : ℕ, k * s n ≤ τ →
          |chainZ (sliceHaar N (L n)) (transferKernel N (L n) β) k (a n * ω n) (b n * ω n) / lam n ^ k -
            chainZ (sliceHaar N (L n)) (transferKernel N (L n) β) 0 (a n * ω n) (b n * ω n) / lam n ^ 0| ≤ η) →
        Tendsto (fun n => ∫ U, (a n * ω n) U * (b n * ω n) U ∂sliceHaar N (L n) -
          (∫ U, a n U * ω n U ^ 2 ∂sliceHaar N (L n)) * ∫ U, b n U * ω n U ^ 2 ∂sliceHaar N (L n)) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, L₀, hL⟩ := uniformGap_cluster h
  refine ⟨L₀, fun L _ hL₀ => ?_⟩
  choose lam ω h1 h2 h3 h4 using fun n => hL (L n) (hL₀ n)
  refine ⟨lam, ω, fun n => ⟨h1 n, h2 n, h3 n⟩, fun a b B s ha hb hs0 hs HT => ?_⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (ha 0)
  have key := factorises_steps (B := B * B) hδ (fun n k => (h4 n (a n) (b n) k).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (ha n) (hb n) (norm_nonneg _) hB) (Real.exp_pos _).le)) hs0 hs HT
  refine key.congr fun n => ?_
  rw [pow_zero, div_one, chainZ_zero]

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.ratio_of_ladder
#print axioms RH.GravityLaw.CircleBox.ym_uniformGap
#print axioms RH.GravityLaw.CircleBox.ym_slab
#print axioms RH.GravityLaw.CircleBox.circle_ladder
#print axioms RH.GravityLaw.CircleBox.ym_uniformTime_trivial
