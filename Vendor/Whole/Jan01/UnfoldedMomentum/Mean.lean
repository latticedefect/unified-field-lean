import Vendor.Whole.Dec31.UnfoldedOnly.Conc

/-!
# The means of observables, for a universe in any copies of the table

Third file. If the smeared fields of states of bounded energy have the values they have on a universe `w`, then so have the means of every bounded continuous observable of one point that no relabelling changes, with any continuous weight along the circle. The universe may cross walls, or lie on them.

* `obs_sees_any`: finitely many of the observables `obsO` see where a point is, up to a relabelling, near any compact set of the half plane.
* `rare`: the configurations with a point of the arc `[κ, L − κ]` away from every copy of the universe are rare.
* **`mean_limit`**: `a ∑ c(θ_j) ⟨φ(z_j)⟩ → ∮ c φ(w)`.

Used by name: `detect`, `dev_le`, `big_le`, `meas_big` (`UnfoldedOnly/Conc.lean`); `orbObs_apply`, `tendsto_riemann` (`Dec30/EinsteinLimit`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow
open RH.GravityLaw.EinsteinLimit (obsO obsO_lip tendsto_riemann site_mem bump_near)
open RH.GravityLaw.RootIILimit (test_bound)

open scoped Topology InnerProductSpace ComplexConjugate ContDiff

/-- **Finitely many observables see where a point is**, up to a relabelling. -/
theorem obs_sees_any {K : Set ℍ} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) : ∃ (S : Finset ℕ) (δ : ℝ), 0 < δ ∧ ∀ z : ℍ, ∀ u ∈ K, (∀ v ∈ S, |(obsO v).1 z - (obsO v).1 u| < δ) → ∃ g : W, dist (g • z) u < ρ := by
  obtain ⟨e, he0, he2, he3⟩ : ∃ e : ℝ, 0 < e ∧ 3 * e ≤ ρ ∧ 2 * e < 1 := ⟨min (ρ / 3) (1 / 4), by positivity, by linarith [min_le_left (ρ / 3) (1 / 4)], by linarith [min_le_right (ρ / 3) (1 / 4)]⟩
  obtain ⟨S, hS⟩ := hK.elim_finite_subcover (fun v : ℕ => Metric.ball (TopologicalSpace.denseSeq ℍ v) e) (fun _ => Metric.isOpen_ball) fun u _ => by
    obtain ⟨v, hv⟩ := (TopologicalSpace.denseRange_denseSeq ℍ).exists_dist_lt u he0
    exact mem_iUnion.2 ⟨v, Metric.mem_ball.2 hv⟩
  refine ⟨S, e, he0, fun z u hu H => ?_⟩
  obtain ⟨v, hv, hb⟩ := mem_iUnion₂.1 (hS hu)
  have H1 := H v hv
  rw [obsO, orbObs_apply, orbObs_apply] at H1
  rw [Metric.mem_ball] at hb
  have u1 : Metric.infDist u (range fun g : W => g • TopologicalSpace.denseSeq ℍ v) < e :=
    (Metric.infDist_le_dist_of_mem (show TopologicalSpace.denseSeq ℍ v ∈ range fun g : W => g • TopologicalSpace.denseSeq ℍ v from ⟨1, one_smul _ _⟩)).trans_lt hb
  have z1 : Metric.infDist z (range fun g : W => g • TopologicalSpace.denseSeq ℍ v) < 2 * e := by
    have k1 := (abs_lt.1 H1).2
    have k2 := min_le_left (Metric.infDist u (range fun g : W => g • TopologicalSpace.denseSeq ℍ v)) 1
    rcases min_lt_iff.1 (show min (Metric.infDist z (range fun g : W => g • TopologicalSpace.denseSeq ℍ v)) 1 < 2 * e by linarith) with k | k
    · exact k
    · linarith
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := (Metric.infDist_lt_iff (range_nonempty _)).1 z1
  have k1 : dist (g⁻¹ • z) (TopologicalSpace.denseSeq ℍ v) = dist z (g • TopologicalSpace.denseSeq ℍ v) := by rw [← dist_smul g, smul_inv_smul]
  have k2 := dist_triangle (g⁻¹ • z) (TopologicalSpace.denseSeq ℍ v) u
  rw [dist_comm (TopologicalSpace.denseSeq ℍ v) u] at k2
  have k3 : dist z (g • TopologicalSpace.denseSeq ℍ v) < 2 * e := hg
  exact ⟨g⁻¹, by linarith⟩

variable {L : ℝ} {w : ℝ → ℍ} {n : ℝ → ℕ} {y : ∀ ħ, HU (n ħ)} {E : ℝ}

/-- **The configurations away from every copy of the universe are rare.** -/
theorem rare (hL : 0 < L) (hw : Continuous w) (hn : Tendsto n (𝓝[>] 0) atTop) (hy : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖y ħ‖ = 1)
    (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ q : QU (n ħ) 1, embU (n ħ) 1 q = y ħ ∧ ((n ħ : ℝ) + 1) * ∑ i, ‖gapC (n ħ) i q‖ ^ 2 ≤ E)
    (hf : ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪y ħ, UnfoldedLattice.phaseU (smear L (fun _ => obsO) (n ħ) v h) (y ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (w θ) : ℝ) : ℂ) * Complex.I))))
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) : ∀ ε > 0, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ A : Set (Cf (n ħ)), MeasurableSet A ∧ ∫ z in A, ‖y ħ z‖ ^ 2 ∂muU (n ħ) ≤ ε ∧
      ∀ z ∉ A, ∀ j : Fin (n ħ + 1), (j : ℝ) * (L / ((n ħ : ℝ) + 1)) ∈ Icc κ (L - κ) → ∃ g : W, dist (g • z j) (w (j * (L / ((n ħ : ℝ) + 1)))) < ρ := by
  intro ε hε
  have hKc : IsCompact (w '' Icc 0 L) := isCompact_Icc.image hw
  obtain ⟨S, δ, hδ, hsee⟩ := obs_sees_any hKc hρ
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 2 * (|E| + 1) / ε := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨Q, r, d, hd, -, hdet⟩ := detect hL hw le_rfl hκ (show L - κ < L by linarith) le_rfl S hδ M
  -- each event is rare
  have hdev : ∀ v : ℕ, ∀ q ∈ Q, Tendsto (fun ħ => ∫ z in {z | d q ≤ |smear L (fun _ => obsO) (n ħ) v (bump hL q r) z - ∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ * (obsO v).1 (w θ)|}, ‖y ħ z‖ ^ 2 ∂muU (n ħ)) (𝓝[>] 0) (𝓝 0) := fun v q hq => by
    obtain ⟨B, hB0, hB⟩ := test_bound hL (bump hL q r)
    obtain ⟨c, hc⟩ : ∃ c, c = ∫ θ in (0 : ℝ)..L, (bump hL q r).1 θ * (obsO v).1 (w θ) := ⟨_, rfl⟩
    obtain ⟨s, hs, hs1⟩ : ∃ s : ℝ, 0 < s ∧ s * (L * B * ‖(obsO v).1‖ + |c|) ≤ 1 := by
      refine ⟨1 / (L * B * ‖(obsO v).1‖ + |c| + 1), by positivity, ?_⟩
      rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
    have hf' := hf v (s • bump hL q r)
    rw [show (∫ θ in (0 : ℝ)..L, (s • bump hL q r).1 θ * (obsO v).1 (w θ)) = s * c by
      rw [hc, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun θ _ => by
        show s * (bump hL q r).1 θ * _ = _
        ring] at hf'
    have t1 := (tendsto_iff_norm_sub_tendsto_zero.1 hf').const_mul (8 / (s * d q) ^ 2)
    rw [mul_zero] at t1
    refine squeeze_zero' (Eventually.of_forall fun ħ => integral_nonneg fun z => by positivity) ?_ t1
    filter_upwards [hy] with ħ hħ
    rw [← hc]
    refine dev_le hħ (smear L (fun _ => obsO) (n ħ) v (bump hL q r)) (smear L (fun _ => obsO) (n ħ) v (s • bump hL q r)) (fun z => ?_) hs (hd q hq) fun z => ?_
    · rw [smear_apply, smear_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show (s • bump hL q r).1 (i * (L / (n ħ + 1))) = s * (bump hL q r).1 (i * (L / (n ħ + 1))) from rfl]; ring
    · refine (mul_le_mul_of_nonneg_left ?_ hs.le).trans hs1
      exact (abs_sub _ _).trans (add_le_add_left (abs_smear_le hL.le _ _ _ _ hB z) _)
  have hsum : Tendsto (fun ħ => ∑ a ∈ S ×ˢ Q, ∫ z in {z | d a.2 ≤ |smear L (fun _ => obsO) (n ħ) a.1 (bump hL a.2 r) z - ∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (w θ)|}, ‖y ħ z‖ ^ 2 ∂muU (n ħ)) (𝓝[>] 0) (𝓝 0) := by
    have := tendsto_finsetSum (S ×ˢ Q) fun a ha => hdev a.1 a.2 (Finset.mem_product.1 ha).2
    simpa using this
  filter_upwards [hE, hn.eventually hdet, hsum.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity))] with ħ hE hdet hsum
  obtain ⟨q, hq, hEq⟩ := hE
  have iy := integrable_sq (y ħ)
  obtain ⟨D, hD⟩ : ∃ D : ℕ × ℝ → Set (Cf (n ħ)), D = fun a => {z | d a.2 ≤ |smear L (fun _ => obsO) (n ħ) a.1 (bump hL a.2 r) z - ∫ θ in (0 : ℝ)..L, (bump hL a.2 r).1 θ * (obsO a.1).1 (w θ)|} := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : Set (Cf (n ħ)), G = {z | M < ((n ħ : ℝ) + 1) * coupling z} := ⟨_, rfl⟩
  have mG : MeasurableSet G := hG ▸ meas_big (N := n ħ) ((n ħ : ℝ) + 1) M
  have mD : ∀ a, MeasurableSet (D a) := fun a => by
    rw [hD]
    exact (isClosed_le continuous_const (((smear L (fun _ => obsO) (n ħ) a.1 (bump hL a.2 r)).continuous.sub continuous_const).abs)).measurableSet
  have hsum' : ∑ a ∈ S ×ˢ Q, ∫ z in D a, ‖y ħ z‖ ^ 2 ∂muU (n ħ) < ε / 2 := by rw [hD]; exact hsum
  have mA : MeasurableSet (G ∪ ⋃ a ∈ S ×ˢ Q, D a) := mG.union (Finset.measurableSet_biUnion _ fun a _ => mD a)
  refine ⟨G ∪ ⋃ a ∈ S ×ˢ Q, D a, mA, ?_, fun z hz j hj => ?_⟩
  · have pt : ∀ z, (G ∪ ⋃ a ∈ S ×ˢ Q, D a).indicator (fun z => ‖y ħ z‖ ^ 2) z ≤ G.indicator (fun z => ‖y ħ z‖ ^ 2) z + ∑ a ∈ S ×ˢ Q, (D a).indicator (fun z => ‖y ħ z‖ ^ 2) z := fun z => by
      have p0 : 0 ≤ G.indicator (fun z => ‖y ħ z‖ ^ 2) z := indicator_nonneg (fun _ _ => by positivity) _
      have s0 : ∀ a, 0 ≤ (D a).indicator (fun z => ‖y ħ z‖ ^ 2) z := fun a => indicator_nonneg (fun _ _ => by positivity) _
      have s1 : 0 ≤ ∑ a ∈ S ×ˢ Q, (D a).indicator (fun z => ‖y ħ z‖ ^ 2) z := Finset.sum_nonneg fun a _ => s0 a
      by_cases hz : z ∈ G ∪ ⋃ a ∈ S ×ˢ Q, D a
      · rw [indicator_of_mem hz]
        rcases hz with h | h
        · rw [indicator_of_mem h]; linarith
        · obtain ⟨a, ha, h⟩ := mem_iUnion₂.1 h
          have := Finset.single_le_sum (f := fun a => (D a).indicator (fun z => ‖y ħ z‖ ^ 2) z) (fun a _ => s0 a) ha
          simp only [indicator_of_mem h] at this
          linarith
      · rw [indicator_of_notMem hz]; linarith
    have iD : ∀ a, Integrable ((D a).indicator fun z => ‖y ħ z‖ ^ 2) (muU (n ħ)) := fun a => iy.indicator (mD a)
    have fin := integral_mono (iy.indicator mA) ((iy.indicator mG).add (integrable_finsetSum _ fun a _ => iD a)) pt
    rw [integral_indicator mA, integral_add' (iy.indicator mG) (integrable_finsetSum _ fun a _ => iD a), integral_finsetSum _ fun a _ => iD a, integral_indicator mG, Finset.sum_congr rfl fun a _ => integral_indicator (mD a)] at fin
    have b1 := big_le (M := M) q (show 0 ≤ (n ħ : ℝ) + 1 by positivity)
    rw [hq, ← hG] at b1
    have b2 : ∫ z in G, ‖y ħ z‖ ^ 2 ∂muU (n ħ) ≤ ε / 2 := by
      have b3 := b1.trans (hEq.trans (le_abs_self E))
      rw [mul_comm, ← le_div_iff₀ hM0] at b3
      refine b3.trans ?_
      rw [hM, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [abs_nonneg E]
    linarith
  · rw [mem_union, not_or, mem_iUnion₂] at hz
    obtain ⟨z1, z2⟩ := hz
    rw [hG] at z1
    refine hsee (z j) _ ⟨_, site_mem hL j, rfl⟩ fun v hv => ?_
    by_contra hcon
    obtain ⟨q', hq', hc⟩ := hdet z (not_lt.1 z1) j hj v hv (not_lt.1 hcon)
    exact z2 ⟨(v, q'), Finset.mem_product.2 ⟨hv, hq'⟩, by rw [hD]; exact hc⟩

/-- The points near the ends of the circle are few. -/
theorem few (hL : 0 < L) {κ : ℝ} (hκ : 0 < κ) (n : ℕ) : L / ((n : ℝ) + 1) * ((Finset.univ.filter fun j : Fin (n + 1) => ¬(j : ℝ) * (L / ((n : ℝ) + 1)) ∈ Icc κ (L - κ)).card : ℝ) ≤ 2 * κ + 2 * (L / ((n : ℝ) + 1)) := by
  classical
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = L / ((n : ℝ) + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hL' : L = ((n : ℝ) + 1) * a := by rw [ha]; field_simp
  rw [← ha]
  have one : ((Finset.univ.filter fun j : Fin (n + 1) => (j : ℝ) * a < κ).card : ℝ) ≤ κ / a + 1 := by
    have h1 : (Finset.univ.filter fun j : Fin (n + 1) => (j : ℝ) * a < κ).card ≤ (Finset.range (⌊κ / a⌋₊ + 1)).card :=
      Finset.card_le_card_of_injOn (fun j : Fin (n + 1) => (j : ℕ)) (fun j hj => by
        have := (Finset.mem_filter.1 hj).2
        rw [Finset.coe_range, mem_Iio, Nat.lt_succ_iff]
        exact Nat.le_floor (by rw [le_div_iff₀ ha0]; exact this.le)) (fun i _ j _ h => Fin.ext h)
    rw [Finset.card_range] at h1
    have h2 : ((⌊κ / a⌋₊ + 1 : ℕ) : ℝ) ≤ κ / a + 1 := by push_cast; linarith [Nat.floor_le (show 0 ≤ κ / a by positivity)]
    exact (by exact_mod_cast h1 : ((Finset.univ.filter fun j : Fin (n + 1) => (j : ℝ) * a < κ).card : ℝ) ≤ ((⌊κ / a⌋₊ + 1 : ℕ) : ℝ)).trans h2
  have two : (Finset.univ.filter fun j : Fin (n + 1) => L - κ < (j : ℝ) * a).card ≤ (Finset.univ.filter fun j : Fin (n + 1) => (j : ℝ) * a < κ).card :=
    Finset.card_le_card_of_injOn Fin.rev (fun j hj => by
      have h1 : L - κ < (j : ℝ) * a := (Finset.mem_filter.1 hj).2
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
      have h2 : ((Fin.rev j : Fin (n + 1)) : ℝ) = (n : ℝ) - j := by
        rw [Fin.val_rev, Nat.cast_sub (by omega)]; push_cast; ring
      rw [h2]; nlinarith) Fin.rev_injective.injOn
  have three : (Finset.univ.filter fun j : Fin (n + 1) => ¬(j : ℝ) * a ∈ Icc κ (L - κ)).card ≤ (Finset.univ.filter fun j : Fin (n + 1) => (j : ℝ) * a < κ).card + (Finset.univ.filter fun j : Fin (n + 1) => L - κ < (j : ℝ) * a).card := by
    refine (Finset.card_le_card fun j hj => ?_).trans (Finset.card_union_le _ _)
    have h1 := (Finset.mem_filter.1 hj).2
    rw [mem_Icc, not_and_or, not_le, not_le] at h1
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    exact h1.imp (fun h => ⟨Finset.mem_univ _, h⟩) fun h => ⟨Finset.mem_univ _, h⟩
  have four : ((Finset.univ.filter fun j : Fin (n + 1) => ¬(j : ℝ) * a ∈ Icc κ (L - κ)).card : ℝ) ≤ 2 * (κ / a + 1) := by
    have : ((Finset.univ.filter fun j : Fin (n + 1) => ¬(j : ℝ) * a ∈ Icc κ (L - κ)).card : ℝ) ≤ 2 * (Finset.univ.filter fun j : Fin (n + 1) => (j : ℝ) * a < κ).card := by exact_mod_cast (by omega)
    linarith
  refine (mul_le_mul_of_nonneg_left four ha0.le).trans (le_of_eq ?_)
  field_simp

/-- The observable of one point against the density of the state. -/
theorem int_obs {N : ℕ} {φ : ℍ → ℝ} (cφ : Continuous φ) {B : ℝ} (bφ : ∀ z, |φ z| ≤ B) (x : HU N) (j : Fin (N + 1)) : Integrable (fun z => φ (z j) * ‖x z‖ ^ 2) (muU N) :=
  (integrable_sq x).bdd_mul (c := B) (cφ.comp (continuous_apply j)).aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact bφ _)

/-- **The mean of an observable along the circle tends to its value on the universe**, whatever walls the universe crosses. -/
theorem mean_limit (hL : 0 < L) (hw : Continuous w) (hn : Tendsto n (𝓝[>] 0) atTop) (hy : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ‖y ħ‖ = 1)
    (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∃ q : QU (n ħ) 1, embU (n ħ) 1 q = y ħ ∧ ((n ħ : ℝ) + 1) * ∑ i, ‖gapC (n ħ) i q‖ ^ 2 ≤ E)
    (hf : ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪y ħ, UnfoldedLattice.phaseU (smear L (fun _ => obsO) (n ħ) v h) (y ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (obsO v).1 (w θ) : ℝ) : ℂ) * Complex.I))))
    {φ : ℍ → ℝ} (cφ : Continuous φ) (iφ : ∀ (g : W) z, φ (g • z) = φ z) {B : ℝ} (bφ : ∀ z, |φ z| ≤ B) {c : ℝ → ℝ} (hc : Continuous c) :
    Tendsto (fun ħ => L / ((n ħ : ℝ) + 1) * ∑ j : Fin (n ħ + 1), c (j * (L / ((n ħ : ℝ) + 1))) * ∫ z, φ (z j) * ‖y ħ z‖ ^ 2 ∂muU (n ħ)) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, c θ * φ (w θ))) := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (bφ UpperHalfPlane.I)
  obtain ⟨H', hH'⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := L)).exists_bound_of_continuousOn hc.continuousOn
  obtain ⟨H, hH⟩ : ∃ H, H = max H' 0 := ⟨_, rfl⟩
  have hH0 : 0 ≤ H := hH ▸ le_max_right _ _
  have bc : ∀ (m : ℕ) (j : Fin (m + 1)), |c (j * (L / ((m : ℝ) + 1)))| ≤ H := fun m j => (hH' _ (site_mem hL j)).trans (hH ▸ le_max_left _ _)
  have hR : Tendsto (fun ħ => ∑ j : Fin (n ħ + 1), L / ((n ħ : ℝ) + 1) * (c (j * (L / (n ħ + 1))) * φ (w (j * (L / (n ħ + 1)))))) (𝓝[>] 0) (𝓝 (∫ θ in (0 : ℝ)..L, c θ * φ (w θ))) :=
    (tendsto_riemann hL (hc.mul (cφ.comp hw))).comp hn
  suffices hd : Tendsto (fun ħ => (L / ((n ħ : ℝ) + 1) * ∑ j : Fin (n ħ + 1), c (j * (L / ((n ħ : ℝ) + 1))) * ∫ z, φ (z j) * ‖y ħ z‖ ^ 2 ∂muU (n ħ)) -
      ∑ j : Fin (n ħ + 1), L / ((n ħ : ℝ) + 1) * (c (j * (L / (n ħ + 1))) * φ (w (j * (L / (n ħ + 1)))))) (𝓝[>] 0) (𝓝 0) by
    have := hd.add hR
    rw [zero_add] at this
    exact this.congr fun ħ => sub_add_cancel _ _
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 * B * H + L * H + 2 * B * H * L + 1 := ⟨_, rfl⟩
  have hP0 : 0 < P := by rw [hP]; positivity
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = ε / (8 * P) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  have hPe : P * e = ε / 8 := by rw [he]; field_simp
  obtain ⟨ρ, hρ, hmod⟩ := Metric.mem_uniformity_dist.1 ((isCompact_Icc (a := (0 : ℝ)) (b := L)).image hw |>.uniformContinuousAt_of_continuousAt φ (fun z _ => cφ.continuousAt) (Metric.dist_mem_uniformity he0))
  have hsm : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), L / ((n ħ : ℝ) + 1) < e := by
    have t : Tendsto (fun m : ℕ => L / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      have t := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul L
      rw [mul_zero] at t
      exact t.congr fun m => mul_one_div _ _
    exact (t.comp hn).eventually (gt_mem_nhds he0)
  filter_upwards [hy, rare hL hw hn hy hE hf he0 hρ e he0, hsm] with ħ hy hA hsm
  obtain ⟨A, mA, hA1, hA2⟩ := hA
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = L / ((n ħ : ℝ) + 1) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hnL : ((n ħ : ℝ) + 1) * a = L := by rw [ha]; field_simp
  have hw1 : ∫ z, ‖y ħ z‖ ^ 2 ∂muU (n ħ) = 1 := by rw [← norm_sq_ae (EventuallyEq.refl _ _), hy, one_pow]
  have iy := integrable_sq (y ħ)
  have hfew := few hL he0 (n ħ)
  rw [← ha] at hA2 hsm hfew ⊢
  obtain ⟨F, hF⟩ : ∃ F : Cf (n ħ) → ℝ, F = fun z => a * ∑ j : Fin (n ħ + 1), c (j * a) * (φ (z j) - φ (w (j * a))) := ⟨_, rfl⟩
  have cF : Continuous F := by
    rw [hF]
    exact continuous_const.mul (continuous_finsetSum _ fun j _ => continuous_const.mul ((cφ.comp (continuous_apply j)).sub continuous_const))
  have bj : ∀ (z : Cf (n ħ)) (j : Fin (n ħ + 1)), |c (j * a) * (φ (z j) - φ (w (j * a)))| ≤ 2 * B * H := fun z j => by
    rw [abs_mul]
    have h1 : |φ (z j) - φ (w (j * a))| ≤ 2 * B := (abs_sub _ _).trans (by linarith [bφ (z j), bφ (w (j * a))])
    have h2 : |c (j * a)| ≤ H := by rw [ha]; exact bc _ j
    calc _ ≤ H * (2 * B) := mul_le_mul h2 h1 (abs_nonneg _) hH0
      _ = _ := by ring
  have bF : ∀ z, |F z| ≤ 2 * B * H * L := fun z => by
    rw [hF]; simp only
    rw [abs_mul, abs_of_pos ha0]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => bj z j)) ha0.le).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← hnL]; push_cast; ring
  have gF : ∀ z ∉ A, |F z| ≤ L * H * e + 2 * B * H * (4 * e) := fun z hz => by
    classical
    rw [hF]; simp only
    rw [abs_mul, abs_of_pos ha0]
    have h1 : ∀ j : Fin (n ħ + 1), |c (j * a) * (φ (z j) - φ (w (j * a)))| ≤ H * e + if ¬(j : ℝ) * a ∈ Icc e (L - e) then 2 * B * H else 0 := fun j => by
      by_cases hj : (j : ℝ) * a ∈ Icc e (L - e)
      swap
      · rw [if_pos hj]
        have := bj z j; have : 0 ≤ H * e := by positivity
        linarith
      · rw [if_neg (not_not.2 hj)]
        obtain ⟨g, hg⟩ := hA2 z hz j hj
        have h2 := hmod (by rw [dist_comm]; exact hg : dist (w (j * a)) (g • z j) < ρ) ⟨_, by rw [ha]; exact site_mem hL j, rfl⟩
        have h2 : dist (φ (w (j * a))) (φ (g • z j)) < e := h2
        rw [iφ, Real.dist_eq, abs_sub_comm] at h2
        rw [abs_mul, add_zero]
        exact mul_le_mul (by rw [ha]; exact bc _ j) h2.le (abs_nonneg _) hH0
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h1 j)) ha0.le).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, mul_add]
    refine add_le_add (le_of_eq (by rw [← hnL]; push_cast; ring)) ?_
    rw [← mul_assoc, mul_comm]
    exact mul_le_mul_of_nonneg_left (hfew.trans (by linarith)) (by positivity)
  have iF : Integrable (fun z => F z * ‖y ħ z‖ ^ 2) (muU (n ħ)) := iy.bdd_mul (c := 2 * B * H * L) cF.aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact bF z)
  have e1 : (a * ∑ j : Fin (n ħ + 1), c (j * a) * ∫ z, φ (z j) * ‖y ħ z‖ ^ 2 ∂muU (n ħ)) - ∑ j : Fin (n ħ + 1), a * (c (j * a) * φ (w (j * a))) = ∫ z, F z * ‖y ħ z‖ ^ 2 ∂muU (n ħ) := by
    have e2 : ∀ j : Fin (n ħ + 1), c (j * a) * ∫ z, φ (z j) * ‖y ħ z‖ ^ 2 ∂muU (n ħ) - c (j * a) * φ (w (j * a)) = ∫ z, c (j * a) * (φ (z j) - φ (w (j * a))) * ‖y ħ z‖ ^ 2 ∂muU (n ħ) := fun j => by
      have e3 : (fun z : Cf (n ħ) => c (j * a) * (φ (z j) - φ (w (j * a))) * ‖y ħ z‖ ^ 2) = fun z => c (j * a) * (φ (z j) * ‖y ħ z‖ ^ 2) - c (j * a) * φ (w (j * a)) * ‖y ħ z‖ ^ 2 := by funext z; ring
      rw [e3, integral_sub ((int_obs cφ bφ _ j).const_mul _) (iy.const_mul _), integral_const_mul, integral_const_mul, hw1, mul_one]
    have i2 : ∀ j : Fin (n ħ + 1), Integrable (fun z => c (j * a) * (φ (z j) - φ (w (j * a))) * ‖y ħ z‖ ^ 2) (muU (n ħ)) := fun j =>
      iy.bdd_mul (c := 2 * B * H) (continuous_const.mul ((cφ.comp (continuous_apply j)).sub continuous_const)).aestronglyMeasurable (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact bj z j)
    rw [← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun j _ => e2 j, ← integral_finsetSum _ fun j _ => i2 j, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hF]
    rw [mul_assoc, Finset.sum_mul]
  rw [dist_zero_right, e1]
  have ind : Integrable (A.indicator fun z => ‖y ħ z‖ ^ 2) (muU (n ħ)) := iy.indicator mA
  have h3 : ‖∫ z, F z * ‖y ħ z‖ ^ 2 ∂muU (n ħ)‖ ≤ ∫ z, ((L * H * e + 2 * B * H * (4 * e)) * ‖y ħ z‖ ^ 2 + 2 * B * H * L * A.indicator (fun z => ‖y ħ z‖ ^ 2) z) ∂muU (n ħ) := by
    refine norm_integral_le_of_norm_le ((iy.const_mul _).add (ind.const_mul _)) (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have p : 0 ≤ ‖y ħ z‖ ^ 2 := by positivity
    by_cases hz : z ∈ A
    · rw [indicator_of_mem hz]
      have := mul_le_mul_of_nonneg_right (bF z) p
      have : 0 ≤ (L * H * e + 2 * B * H * (4 * e)) * ‖y ħ z‖ ^ 2 := by positivity
      linarith
    · rw [indicator_of_notMem hz, mul_zero, add_zero]
      exact mul_le_mul_of_nonneg_right (gF z hz) p
  rw [integral_add (iy.const_mul _) (ind.const_mul _), integral_const_mul, integral_const_mul, hw1, mul_one, integral_indicator mA] at h3
  refine h3.trans_lt ?_
  have h4 := mul_le_mul_of_nonneg_left hA1 (show 0 ≤ 2 * B * H * L by positivity)
  have q1 : 0 ≤ L * H * e := by positivity
  have q2 : 0 ≤ 2 * B * H * e := by positivity
  have q3 : 0 ≤ 2 * B * H * L * e := by positivity
  rw [hP] at hPe
  nlinarith

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.rare
#print axioms RH.GravityLaw.UnfoldedOnly.mean_limit
