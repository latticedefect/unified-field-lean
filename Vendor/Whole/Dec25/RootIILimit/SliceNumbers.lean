import Vendor.Whole.Dec25.RootIILimit.SeedGap
import Vendor.Whole.Dec25.RootIILimit.BilliardForm
import Vendor.Whole.Dec25.RootIILimit.TimesSmooth

/-!
# When the coupling is renormalised by more than `√n`, the fields become numbers: every property of `CoreInputs` but `signal` holds, and `signal` fails

* `Numbers`: on the reference state the insertion of `h` at the time `τ` is, in the limit, multiplication by a number that does not depend on `τ`, uniformly for `τ` in bounded intervals.
  For any lattices it gives `UniformTimes`, `LatticeSlice`, `LatticeCausal`, `LatticeLocal` (`numbers_times`, `numbers_slice`, `numbers_causal`, `numbers_local`) and refutes
  `LatticeSignal` (`numbers_not_signal`).
* **`numbers_gowdy`**: the Gowdy lattices have it, with nothing assumed, when `(n + 1)/(ħ Z ħ n)² → 0`, for insertions with a slope bounded in `n`.
* **`gowdy_all_but_signal`**: so for these renormalisations `times`, `tests`, `slice`, `causal`, `arcs` of `CoreInputs` are theorems and `signal` is false.
* **`signal_bound`**: for every renormalisation: `LatticeSignal` alone gives `(ħ Z ħ n)² ≤ C (n + 1)` for all large `n`.
* **`renormalised_not_signal`**: there are observables that distinguish the points of the table, a `Z` with `Renormalised`, and evolutions, for which at every `ħ ≥ 1` all this happens.
  So `signal` does not follow from the first conjuncts of `GowdyCore`: it is a condition on `Z`.

**What the theorems about `slice` and `arcs` are worth**: here they hold for a trivial reason, the fields of all times being the same numbers. They show that the properties are consistent with
the first conjuncts, not that a field with a dynamics has them. For a bounded `Z`, among them `Z = 1`, nothing is decided here.

The proof: `flow_form` bounds the energy of the evolved lowest state, at the coupling `0`, above the lowest eigenvalue by a constant times `(n + 1)/(ħZ)²`; the gap at the coupling `0` does not
depend on `n` (`gap_zero`), so the state stays near the line of the product state, and on that state an insertion is nearly a number (`insertion_near_line`).

Used by name: `flow_form`, `formK` (`BilliardForm.lean`), `gap_zero`, `gap_le_enN`, `insertion_near_line` (`SeedGap.lean`), `enN_eq` (`TimesEnergy.lean`), `lamN_bounds`, `IsGround.energy`
(`ManyPoints/`), `exists_separating_slope` (`TimesSmooth.lean`), `exists_gowdyFlow` (`Root/LatticeFlow.lean`), `uniformTests_of_bounded` (`Words.lean`).
`SeedCollapse.renormalisation_small` is the corresponding exclusion for the whole of `CoreInputs'`, through the evolution clause.
`SeedFast.lean`, written at the same time by another hand, has the same picture for `(n + 1)³/(ħ Z ħ n) → 0`, with the inputs of the evolution clause and the billiards; here the threshold is
`√n`, and `signal_bound` is about every `Z`. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real

variable {L : ℝ}

/-! ## 1. Fields that become numbers -/

section numbers

variable (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (Ω : ∀ n, HN (n + 1)) (l : Filter ℕ)

variable (L) in
/-- **The insertions act on the reference state, along `l`, as numbers `c n v h` that do not depend on the time.** -/
def Numbers : Prop := ∃ c : ℕ → ℕ → Test L → ℂ, (∀ n v h, ‖c n v h‖ ≤ 1) ∧ ∀ (v : ℕ) (h : Test L) (R η : ℝ), 0 < η → ∀ᶠ n in l, ∀ τ, |τ| ≤ R →
  ‖latU n A (V n) (τ, v, h) (Ω n) - c n v h • Ω n‖ ≤ η

/-- The number of a product of insertions. -/
def num (c : ℕ → ℕ → Test L → ℂ) (n : ℕ) (w : List (Insertion L)) : ℂ := (w.map fun a => c n a.2.1 a.2.2).prod

variable {A V Ω l}

theorem norm_num_le {c : ℕ → ℕ → Test L → ℂ} (hc : ∀ n v h, ‖c n v h‖ ≤ 1) (n : ℕ) (w : List (Insertion L)) : ‖num c n w‖ ≤ 1 := by
  induction w with
  | nil => simp [num]
  | cons a w ih =>
    rw [num, List.map_cons, List.prod_cons, norm_mul]
    exact mul_le_one₀ (hc _ _ _) (norm_nonneg _) ih

/-- One more insertion. -/
theorem numbers_step {c : ℕ → ℕ → Test L → ℂ} (hc : ∀ n v h, ‖c n v h‖ ≤ 1) {n : ℕ} {a : Insertion L} {w : List (Insertion L)} {η η' : ℝ}
    (h1 : ‖latU n A (V n) a (Ω n) - c n a.2.1 a.2.2 • Ω n‖ ≤ η) (h2 : ‖act n A (V n) (Ω n) w - num c n w • Ω n‖ ≤ η') :
    ‖act n A (V n) (Ω n) (a :: w) - num c n (a :: w) • Ω n‖ ≤ η + η' := by
  have e : act n A (V n) (Ω n) (a :: w) - num c n (a :: w) • Ω n = num c n w • (latU n A (V n) a (Ω n) - c n a.2.1 a.2.2 • Ω n) +
      latU n A (V n) a (act n A (V n) (Ω n) w - num c n w • Ω n) := by
    rw [map_sub, map_smul, smul_sub, smul_smul, show num c n (a :: w) = num c n w * c n a.2.1 a.2.2 by
      rw [num, List.map_cons, List.prod_cons, mul_comm]; rfl]
    show latU n A (V n) a (act n A (V n) (Ω n) w) - _ = _
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [LinearIsometryEquiv.norm_map]; exact h2))
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_num_le hc n w)).trans h1

/-- **Every product of insertions acts as a number that does not depend on the times.** -/
theorem numbers_act {c : ℕ → ℕ → Test L → ℂ} (hc : ∀ n v h, ‖c n v h‖ ≤ 1) (H : ∀ (v : ℕ) (h : Test L) (R η : ℝ), 0 < η → ∀ᶠ n in l, ∀ τ, |τ| ≤ R →
    ‖latU n A (V n) (τ, v, h) (Ω n) - c n v h • Ω n‖ ≤ η) (w : List (Insertion L)) : ∀ η : ℝ, 0 < η →
      ∀ᶠ n in l, ‖act n A (V n) (Ω n) w - num c n w • Ω n‖ ≤ η := by
  induction w with
  | nil => exact fun η hη => Eventually.of_forall fun n => by simpa [num, act] using hη.le
  | cons a w ih =>
    intro η hη
    filter_upwards [H a.2.1 a.2.2 |a.1| (η / 2) (half_pos hη), ih (η / 2) (half_pos hη)] with n h1 h2
    exact (numbers_step hc (h1 a.1 le_rfl) h2).trans (by linarith)

/-- Two products with the same fields, whatever their times and their order, act alike in the limit. -/
theorem numbers_close {c : ℕ → ℕ → Test L → ℂ} (hc : ∀ n v h, ‖c n v h‖ ≤ 1) (H : ∀ (v : ℕ) (h : Test L) (R η : ℝ), 0 < η → ∀ᶠ n in l, ∀ τ, |τ| ≤ R →
    ‖latU n A (V n) (τ, v, h) (Ω n) - c n v h • Ω n‖ ≤ η) {w w' : List (Insertion L)} (h : ∀ n, num c n w = num c n w') {η : ℝ} (hη : 0 < η) :
      ∀ᶠ n in l, ‖act n A (V n) (Ω n) w - act n A (V n) (Ω n) w'‖ ≤ η := by
  filter_upwards [numbers_act hc H w (η / 2) (half_pos hη), numbers_act hc H w' (η / 2) (half_pos hη)] with n h1 h2
  rw [← h, norm_sub_rev] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add h1 h2).trans (by linarith))

theorem numbers_slice (H : Numbers L A V Ω atTop) : LatticeSlice L A V Ω := fun σ δ hδ w η hη => by
  obtain ⟨c, hc, H⟩ := H
  refine ⟨Finsupp.single (w.map fun a => (σ, a.2)) 1, fun m hm a ha => ?_, ?_⟩
  · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    simpa using hδ
  · filter_upwards [numbers_close hc H (w := w.map fun a => (σ, a.2)) (w' := w) (fun n => by simp [num, Function.comp_def]) hη] with n hn
    rwa [Finsupp.sum_single_index (by simp), one_smul]

theorem numbers_local (H : Numbers L A V Ω atTop) : LatticeLocal L A V Ω := fun d hd => by
  obtain ⟨c, hc, H⟩ := H
  refine ⟨0, fun τ σ _ _ v h δ hδ w w' η hη => ⟨Finsupp.single [(σ, v, h)] 1, fun m hm a ha => ?_, ?_, ?_⟩⟩
  · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    obtain rfl := List.mem_singleton.1 ha
    exact ⟨by simpa using hδ, fun y hy => ⟨y, hy, by simpa [circDist] using hd.le⟩⟩
  · filter_upwards [numbers_close hc H (w := (σ, v, h) :: w) (w' := (τ, v, h) :: w) (fun n => rfl) hη] with n hn
    rw [Finsupp.sum_single_index (by simp), one_smul]
    exact hn
  · filter_upwards [numbers_close hc H (w := (σ, v, -h) :: w') (w' := (τ, v, -h) :: w') (fun n => rfl) hη] with n hn
    rw [Finsupp.sum_single_index (by simp), map_one, one_smul]
    exact hn

/-- The matrix elements of every commutator tend to `0`. -/
theorem numbers_comm (hΩ : ∀ n, ‖Ω n‖ ≤ 1) (H : Numbers L A V Ω l) (a b : Insertion L) (w w' : List (Insertion L)) :
    Tendsto (fun n => ⟪act n A (V n) (Ω n) w, act n A (V n) (Ω n) (a :: b :: w') - act n A (V n) (Ω n) (b :: a :: w')⟫_ℂ) l (𝓝 0) := by
  obtain ⟨c, hc, H⟩ := H
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [numbers_close hc H (w := a :: b :: w') (w' := b :: a :: w') (fun n => by simp only [num, List.map_cons, List.prod_cons]; ring)
    (half_pos hε)] with n hn
  rw [dist_zero_right]
  refine (norm_inner_le_norm _ _).trans_lt ?_
  rw [norm_act]
  exact ((mul_le_of_le_one_left (norm_nonneg _) (hΩ n)).trans hn).trans_lt (half_lt_self hε)

theorem numbers_causal (hΩ : ∀ n, ‖Ω n‖ ≤ 1) (H : Numbers L A V Ω atTop) : LatticeCausal L A V Ω :=
  fun _ _ _ _ _ _ _ w w' => numbers_comm hΩ H _ _ w w'

/-- **Numbers carry no signal**, even along some of the lattices only. -/
theorem numbers_not_signal (hΩ : ∀ n, ‖Ω n‖ ≤ 1) [l.NeBot] (hl : l ≤ atTop) (H : Numbers L A V Ω l) : ¬ LatticeSignal L A V Ω := fun h => by
  obtain ⟨v, u, h', k, τ, σ, -, w, w', γ, hγ, h1⟩ := h (1 / 2) (by norm_num) (by norm_num)
  have h2 := ge_of_tendsto (numbers_comm hΩ H (τ, v, h') (σ, u, k) w w').norm (hl h1)
  rw [norm_zero] at h2
  linarith

theorem numbers_times (H : Numbers L A V Ω atTop) : UniformTimes L A V fun n (_ : Unit) => Ω n := fun _ w v h τ η hη => by
  obtain ⟨c, hc, H⟩ := H
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [H v h (|τ| + 1) (η / 4) (by positivity), numbers_act hc H w (η / 4) (by positivity)] with n h1 h2 τ' hτ'
  have k1 := numbers_step (a := (τ', v, h)) hc (h1 τ' (by have := abs_sub_abs_le_abs_sub τ' τ; linarith)) h2
  have k2 := numbers_step (a := (τ, v, h)) hc (h1 τ (by linarith)) h2
  rw [show num c n ((τ, v, h) :: w) = num c n ((τ', v, h) :: w) from rfl, norm_sub_rev] at k2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (num c n ((τ', v, h) :: w) • Ω n) _).trans ((add_le_add k1 k2).trans (by linarith))

end numbers

/-! ## 2. The Gowdy lattices -/

section gowdy

variable (T : WaveSystem ℕ) {Z : ℝ → ℕ → ℝ} {ħ : ℝ}

/-- **The evolved lowest state stays near the line of the product state**: `γ ‖V τ 0 Ω − ⟪ψ, V τ 0 Ω⟫ ψ‖² ≤ C (n + 1)/(ħZ)²`, for `|τ| ≤ R` and `ħZ` large. -/
theorem evolved_near_line (hL : 0 < L) (R : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ), 0 < ħ * Z ħ n → K / (ħ * Z ħ n) ^ 2 ≤ 1 →
    ∀ {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V → ∀ τ, |τ| ≤ R →
      gapN T n 0 * ‖V τ 0 (vac0 T (gRen Z ħ) n ()) - ⟪vac T (n + 1) le_rfl, V τ 0 (vac0 T (gRen Z ħ) n ())⟫_ℂ • vac T (n + 1) le_rfl‖ ^ 2 ≤
        2 * (K / (ħ * Z ħ n) ^ 2) * (((n : ℝ) + 1) * (1 + lamN T 1 0 0)) := by
  obtain ⟨γ, -, hγ⟩ := gap_zero T
  set M := Real.exp (2 * R) + 2 with hM
  refine ⟨M, by positivity, fun n hn hK V hV τ hτ => ?_⟩
  set z := ħ * Z ħ n with hz
  set u := 1 / z ^ 2 with hu
  have hu0 : 0 < u := by positivity
  have eK : M / z ^ 2 = M * u := by rw [hu]; ring
  rw [eK] at hK ⊢
  have hε := eps_nonneg (gRen Z ħ) n 0
  have eε : eps (gRen Z ħ) n 0 = u := by rw [gRen_eps n hn.le, mul_zero, Real.exp_zero]
  obtain ⟨q, h1, h2⟩ := isGround_vac T (n + 1) hε
  obtain ⟨q', h3, h4⟩ := flow_form T hn hL (le_refl z) hV 0 τ q
  have hx : embN (n + 1) q' = V τ 0 (vac0 T (gRen Z ħ) n ()) := by rw [h3, h1]; rfl
  have nx : ‖embN (n + 1) q'‖ = 1 := by rw [hx, LinearIsometryEquiv.norm_map]; exact norm_vac _ _ _
  have k1 := gap_le_enN T n le_rfl q'
  rw [hx] at k1
  refine k1.trans ?_
  have l0 : 0 ≤ lamN T (n + 1) 0 0 := lam_nonneg T n hn hL
  have l1 : 0 ≤ lamN T 1 0 0 := lam_nonneg T 0 (Z := fun _ _ => 1) (ħ := 1) (by norm_num) hL
  -- the form norm of the lowest state
  have k2 : ‖q‖ ^ 2 ≤ (1 + u) * (1 + lamN T (n + 1) 0 0) := by
    have e1 := IsGround.energy h1 h2
    rw [h1, norm_vac, one_pow, mul_one] at e1
    have e2 : ‖q‖ ^ 2 ≤ (⟪q, formM (n + 1) (eps (gRen Z ħ) n 0) q⟫_ℂ).re := norm_sq_le_inner (one_le_formM (n + 1) hε) q
    have e3 := (lamN_bounds T (n + 1) le_rfl hε 0).2
    rw [sub_zero, eε] at e3
    rw [e1, eε] at e2
    have e4 : 1 / π ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    have e5 : 1 / π ^ 2 * u ≤ u := mul_le_of_le_one_left hu0.le e4
    have e6 := mul_le_mul_of_nonneg_right e5 l0
    nlinarith
  -- the factor of the evolution
  have k3 : formK z 0 τ * (1 + u) ≤ 1 + 2 * (M * u) := by
    have e1 : Real.exp (-2 * τ) / z ^ 2 ≤ Real.exp (2 * R) * u := by
      rw [div_eq_mul_one_div]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hu0.le
      have := neg_abs_le τ
      linarith
    have e2 : 1 + u ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
    have e3 : formK z 0 τ * (1 + u) ≤ Real.exp (M * u) := by
      have e4 : formK z 0 τ = Real.exp (Real.exp (-2 * τ) / z ^ 2) * (1 + u) := by rw [formK, mul_zero, Real.exp_zero]
      rw [e4, show M * u = Real.exp (2 * R) * u + u + u by rw [hM]; ring, Real.exp_add, Real.exp_add]
      gcongr
    have e5 := Real.abs_exp_sub_one_le (x := M * u) (by rw [abs_of_nonneg (by positivity)]; exact hK)
    rw [abs_of_nonneg (show 0 ≤ M * u by positivity)] at e5
    linarith [le_abs_self (Real.exp (M * u) - 1)]
  have k4 : enN T n 0 q' = ‖q'‖ ^ 2 - (1 + lamN T (n + 1) 0 0) := by
    rw [enN_eq, re_inner_pert, nx]; ring
  have k5 : ‖q'‖ ^ 2 ≤ (1 + 2 * (M * u)) * (1 + lamN T (n + 1) 0 0) := by
    refine h4.trans ((mul_le_mul_of_nonneg_left k2 (formK_pos z 0 τ).le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right k3 (by linarith)
  have k6 : 1 + lamN T (n + 1) 0 0 ≤ ((n : ℝ) + 1) * (1 + lamN T 1 0 0) := by
    rw [(hγ n).2]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have k7 : 0 ≤ 2 * (M * u) := by positivity
  rw [k4]
  nlinarith [mul_le_mul_of_nonneg_left k6 k7]

/-- **The fields of the Gowdy lattices become numbers, along `l`, when `(n + 1)/(ħ Z ħ n)² → 0` along `l`.** -/
theorem numbers_gowdy (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) {B : ℕ → ℕ → Obs} (hB : ∀ v, ∃ C, ∀ n, Slope C (B n v)) {l : Filter ℕ} (hl : l ≤ atTop)
    (hg : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (ħ * Z ħ n) ^ 2) l (𝓝 0)) : Numbers L (fun _ => B) V (fun n => vac0 T (gRen Z ħ) n ()) l := by
  obtain ⟨γ, hγ, hgap⟩ := gap_zero T
  set ψ : ∀ n, HN (n + 1) := fun n => vac T (n + 1) le_rfl with hψ
  have nψ : ∀ n, ‖ψ n‖ = 1 := fun n => norm_vac _ _ _
  refine ⟨fun n v h => ⟪ψ n, phaseU (smear L B n v h) (ψ n)⟫_ℂ, fun n v h => ?_, fun v h R η hη => ?_⟩
  · refine (norm_inner_le_norm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map, nψ, one_mul]
  obtain ⟨C, hC⟩ := hB v
  obtain ⟨b, -, hb⟩ := test_bound hL h
  obtain ⟨K, hK0, hK⟩ := evolved_near_line T (Z := Z) (ħ := ħ) hL R
  have hz : ∀ n, 0 < ħ * Z ħ n := fun n => mul_pos hħ (hZ n)
  -- the three small quantities
  have t1 : Tendsto (fun n : ℕ => 4 * C ^ 2 * (L ^ 2 * b ^ 2) / (((n : ℝ) + 1) * γ)) l (𝓝 0) :=
    (tendsto_const_nhds.div_atTop ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hγ)).mono_left hl
  have t2 : Tendsto (fun n : ℕ => 2 * K * (1 + lamN T 1 0 0) / γ * (((n : ℝ) + 1) / (ħ * Z ħ n) ^ 2)) l (𝓝 0) := by
    simpa using hg.const_mul (2 * K * (1 + lamN T 1 0 0) / γ)
  have t3 : Tendsto (fun n : ℕ => K * (((n : ℝ) + 1) / (ħ * Z ħ n) ^ 2)) l (𝓝 0) := by simpa using hg.const_mul K
  have hs : 0 < (η / 3) ^ 2 := by positivity
  filter_upwards [t1.eventually_le_const hs, t2.eventually_le_const hs, t3.eventually_le_const one_pos] with n a1 a2 a3 τ hτ
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set P := phaseU (smear L B n v h) with hP
  set c := ⟪ψ n, P (ψ n)⟫_ℂ with hc
  set x := V n τ 0 (vac0 T (gRen Z ħ) n ()) with hx
  set s := ⟪ψ n, x⟫_ℂ with hsd
  have nx : ‖x‖ = 1 := by rw [hx, LinearIsometryEquiv.norm_map]; exact norm_vac _ _ _
  have nc : ‖c‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by rw [LinearIsometryEquiv.norm_map, nψ, one_mul])
  have ns : ‖s‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by rw [nψ, nx, one_mul])
  -- the insertion on the product state
  have b1 : ‖P (ψ n) - c • ψ n‖ ≤ η / 3 := by
    refine le_of_sq_le_sq (le_trans ?_ a1) (by positivity)
    rw [le_div_iff₀ (by positivity)]
    have k := insertion_near_line T n (hC n) h hb (le_refl (0 : ℝ))
    have k' : ((n : ℝ) + 1) * γ * ‖P (ψ n) - c • ψ n‖ ^ 2 ≤ ((n : ℝ) + 1) * gapN T n 0 * ‖P (ψ n) - c • ψ n‖ ^ 2 := by
      have := (hgap n).1; gcongr
    rw [mul_comm]
    exact k'.trans k
  -- the evolved state
  have b2 : ‖x - s • ψ n‖ ≤ η / 3 := by
    refine le_of_sq_le_sq (le_trans ?_ a2) (by positivity)
    have hq : K / (ħ * Z ħ n) ^ 2 ≤ 1 := by
      refine le_trans ?_ a3
      rw [mul_div_assoc']
      have := hz n
      gcongr
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have k := hK n (hz n) hq (hV n) τ hτ
    have k' : γ * ‖x - s • ψ n‖ ^ 2 ≤ gapN T n 0 * ‖x - s • ψ n‖ ^ 2 := by have := (hgap n).1; gcongr
    have k2 := k'.trans k
    have e : 2 * K * (1 + lamN T 1 0 0) / γ * (((n : ℝ) + 1) / (ħ * Z ħ n) ^ 2) = 2 * (K / (ħ * Z ħ n) ^ 2) * (((n : ℝ) + 1) * (1 + lamN T 1 0 0)) / γ := by ring
    rw [e, le_div_iff₀ hγ, mul_comm]
    exact k2
  -- together
  have e0 : vac0 T (gRen Z ħ) n () = V n 0 τ x := by
    have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S (vac0 T (gRen Z ħ) n ())) ((hV n).comp 0 τ 0)
    rw [(hV n).refl] at this
    exact this.symm
  have e1 : latU n (fun _ => B) (V n) (τ, v, h) (vac0 T (gRen Z ħ) n ()) - c • vac0 T (gRen Z ħ) n () = V n 0 τ (P x - c • x) := by
    rw [map_sub, map_smul, ← e0]; rfl
  show ‖latU n (fun _ => B) (V n) (τ, v, h) (vac0 T (gRen Z ħ) n ()) - c • vac0 T (gRen Z ħ) n ()‖ ≤ η
  rw [e1, LinearIsometryEquiv.norm_map]
  have e2 : P x - c • x = s • (P (ψ n) - c • ψ n) + P (x - s • ψ n) - c • (x - s • ψ n) := by
    rw [map_sub, map_smul, smul_sub, smul_sub, smul_comm c s]; abel
  rw [e2]
  refine (norm_sub_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans ?_)
  rw [norm_smul, norm_smul, LinearIsometryEquiv.norm_map]
  have c1 := (mul_le_of_le_one_left (norm_nonneg _) ns).trans b1
  have c2 := (mul_le_of_le_one_left (norm_nonneg _) nc).trans b2
  linarith

/-- **For a renormalisation larger than `√n` every property of `CoreInputs` but `signal` holds, with nothing assumed, and `signal` is false.** -/
theorem gowdy_all_but_signal (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) {B : ℕ → ℕ → Obs} (hA : ∀ v, ∃ C, ∀ n, ‖(B n v).1‖ ≤ C) (hB : ∀ v, ∃ C, ∀ n, Slope C (B n v))
    (hg : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (ħ * Z ħ n) ^ 2) atTop (𝓝 0)) :
    UniformTimes L (fun _ => B) V (vac0 T (gRen Z ħ)) ∧ UniformTests L (fun _ => B) V (vac0 T (gRen Z ħ)) ∧
      LatticeSlice L (fun _ => B) V (fun n => vac0 T (gRen Z ħ) n ()) ∧ LatticeCausal L (fun _ => B) V (fun n => vac0 T (gRen Z ħ) n ()) ∧
      LatticeLocal L (fun _ => B) V (fun n => vac0 T (gRen Z ħ) n ()) ∧ ¬ LatticeSignal L (fun _ => B) V (fun n => vac0 T (gRen Z ħ) n ()) := by
  have H := numbers_gowdy T hħ hZ hL hV hB le_rfl hg
  have n1 : ∀ n, ‖vac0 T (gRen Z ħ) n ()‖ ≤ 1 := fun n => (norm_vac _ _ _).le
  exact ⟨numbers_times H, uniformTests_of_bounded (laws_of_flow hV) hL (fun n _ => n1 n) fun _ => hA, numbers_slice H, numbers_causal n1 H, numbers_local H,
    numbers_not_signal n1 le_rfl H⟩

/-- **`LatticeSignal` bounds the renormalisation**: `(ħ Z ħ n)² ≤ C (n + 1)` for all large `n`. -/
theorem signal_bound (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
    (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) {B : ℕ → ℕ → Obs} (hB : ∀ v, ∃ C, ∀ n, Slope C (B n v))
    (H : LatticeSignal L (fun _ => B) V fun n => vac0 T (gRen Z ħ) n ()) : ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, (ħ * Z ħ n) ^ 2 ≤ C * ((n : ℝ) + 1) := by
  set f : ℕ → ℝ := fun n => (ħ * Z ħ n) ^ 2 / ((n : ℝ) + 1) with hf
  by_contra hcon
  have hne : (atTop ⊓ comap f atTop : Filter ℕ).NeBot := by
    refine ⟨fun h => hcon ?_⟩
    obtain ⟨s, hs, t, ht, hst⟩ := Filter.inf_eq_bot_iff.1 h
    obtain ⟨t', ht', h1⟩ := mem_comap.1 ht
    obtain ⟨C, hC⟩ := mem_atTop_sets.1 ht'
    refine ⟨C, ?_⟩
    filter_upwards [hs] with n hn
    by_contra hlt
    push Not at hlt
    have : n ∈ s ∩ t := ⟨hn, h1 (hC _ ((le_div_iff₀ (by positivity)).2 hlt.le))⟩
    rw [hst] at this
    exact this
  refine numbers_not_signal (l := atTop ⊓ comap f atTop) (fun n => (norm_vac _ _ _).le) inf_le_left (numbers_gowdy T hħ hZ hL hV hB inf_le_left ?_) H
  have h1 : Tendsto (fun n => (f n)⁻¹) (atTop ⊓ comap f atTop) (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_comap.mono_left inf_le_right)
  exact h1.congr fun n => by rw [hf]; exact inv_div _ _

/-- **`Renormalised` does not give `signal`**: observables that distinguish the points of the table, a renormalisation with `Renormalised`, and lattice evolutions, with all the properties of
`CoreInputs` but `signal` at every `ħ ≥ 1`, where `signal` is false. -/
theorem renormalised_not_signal (hL : 0 < L) : ∃ (f : ℕ → Obs) (Z : ℝ → ℕ → ℝ) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)),
    Separating f ∧ Renormalised Z (fun _ _ => f) f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V ħ n)) ∧ ∀ ħ, 1 ≤ ħ →
      UniformTimes L (fun _ _ => f) (V ħ) (vac0 T (gRen Z ħ)) ∧ UniformTests L (fun _ _ => f) (V ħ) (vac0 T (gRen Z ħ)) ∧
      LatticeSlice L (fun _ _ => f) (V ħ) (fun n => vac0 T (gRen Z ħ) n ()) ∧ LatticeCausal L (fun _ _ => f) (V ħ) (fun n => vac0 T (gRen Z ħ) n ()) ∧
      LatticeLocal L (fun _ _ => f) (V ħ) (fun n => vac0 T (gRen Z ħ) n ()) ∧ ¬ LatticeSignal L (fun _ _ => f) (V ħ) (fun n => vac0 T (gRen Z ħ) n ()) := by
  obtain ⟨f, hf, hs⟩ := exists_separating_slope
  let Z : ℝ → ℕ → ℝ := fun ħ n => if ħ < 1 then 1 else (n : ℝ) + 1
  have hZ : ∀ ħ n, 0 < Z ħ n := fun ħ n => by simp only [Z]; split_ifs <;> positivity
  have hex : ∀ ħ n, ∃ V, 0 < ħ → IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V := fun ħ n => by
    by_cases h : 0 < ħ
    · obtain ⟨V, hV⟩ := exists_gowdyFlow T (Z := Z) n (mul_pos h (hZ ħ n)) hL
      exact ⟨V, fun _ => hV⟩
    · exact ⟨fun _ _ => 1, fun h' => absurd h' h⟩
  choose V hV using hex
  refine ⟨f, Z, V, hf, ⟨fun ħ _ => hZ ħ, fun ε hε => ⟨1, one_pos, fun ħ _ h n => by simpa [Z, h] using hε⟩,
    fun ε hε => ⟨1, one_pos, fun _ _ _ _ _ _ => by simpa using hε⟩⟩, fun ħ h n => hV ħ n h, fun ħ h => ?_⟩
  have h0 : 0 < ħ := one_pos.trans_le h
  refine gowdy_all_but_signal T h0 (hZ ħ) hL (fun n => hV ħ n h0) (fun v => ⟨_, fun _ => le_rfl⟩) (fun v => (hs v).imp fun _ hC _ => hC) ?_
  have e : ∀ n : ℕ, ((n : ℝ) + 1) / (ħ * Z ħ n) ^ 2 = 1 / ħ ^ 2 * ((n : ℝ) + 1)⁻¹ := fun n => by
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [Z, if_neg (not_lt.2 h)]
    field_simp
  simp only [e]
  have := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))).const_mul (1 / ħ ^ 2)
  rw [mul_zero] at this
  exact this

end gowdy

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.numbers_gowdy
#print axioms RH.GravityLaw.RootIILimit.gowdy_all_but_signal
#print axioms RH.GravityLaw.RootIILimit.signal_bound
#print axioms RH.GravityLaw.RootIILimit.renormalised_not_signal
