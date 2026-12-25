import Vendor.Whole.Dec25.RootIILimit.Gram
import Vendor.Whole.Dec25.RootIILimit.FlowUnique
import Vendor.Whole.Dec24.GravityLaw.Root.Circle

/-!
# Products of insertions at many times on the lattices, and their convergence along a subsequence

The time-dependent analogue of `RH.GravityLaw.ManyPoints.Compactness`. `ω n i` are vectors of the lattice theories with `n + 1` points from
which the products of insertions start (the state of lowest energy at the time `0`; or, for every time `σ`, that of the time `σ` carried back to `0`).

* `latU`: the insertion `V 0 τ e^{iΦ} V τ 0` as a unitary operator. `act`: a product of insertions on a vector; `latState_eq_act`.
* **`UniformTimes`**: the insertions are continuous in the time, uniformly in the number of points (the analogue of `UniformTime`).
  `insertion_continuous`: at each number of points they are continuous, so only large `n` count (`uniformTimes_all`).
* `UniformTests`: they are continuous in the test function, uniformly in the number of points. `uniformTests_of_bounded`: proved when the
  insertions of each field are bounded uniformly, as in `ManyPoints.uniformField_of_bounded`.
* `SeedsDense`: a countable set of the starting vectors is dense in all of them, uniformly in `n`. Trivial for one starting vector.
* **`exists_subseq_act`**: under the three bounds, along every sequence of lattices a subsequence of **all** the correlations of products of
  insertions at all times converges.
* `act_shift_int`: the products of insertions moved by a multiple of the lattice spacing (from `flow_translation`).

Used by name: `IsLatticeFlow`, `latField`, `latState` (`Root/Wave.lean`), `phaseU` (`Root/Circle.lean`), `phaseOp_add`, `smear_add`, `abs_smear_le`,
`norm_phaseOp_sub_le` (`ManyPoints/Lattice.lean`), `exists_countable_tests` (`ManyPoints/Compactness.lean`), `phaseOp_shift`, `smear_shift`,
`vac_unique` (`ManyPoints/Vacuum.lean`), `absV`, `IsGround.abs`.
New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {L : ℝ}

/-! ## 1. Insertions as unitary operators -/

section one

variable (n : ℕ) (A : ℝ → ℕ → ℕ → Obs) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1))

/-- The insertion `V 0 τ e^{iΦ_v(h)} V τ 0`. -/
def latU (a : Insertion L) : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) :=
  ((V a.1 0).trans (phaseU (smear L (A a.1) n a.2.1 a.2.2))).trans (V 0 a.1)

theorem latU_apply (a : Insertion L) (x : HN (n + 1)) : latU n A V a x = latField L n A V a x := rfl

/-- A product of insertions applied to the vector `x`. -/
def act (x : HN (n + 1)) : List (Insertion L) → HN (n + 1)
  | [] => x
  | a :: w => latU n A V a (act x w)

theorem latState_eq_act {κ : Type*} (T : WaveSystem κ) (g : ℕ → ℝ → ℝ) (w : List (Insertion L)) :
    latState T L g n A V w = act n A V (vac T (n + 1) (eps_nonneg g n 0)) w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [latState, ih]; rfl

theorem norm_act (x : HN (n + 1)) (w : List (Insertion L)) : ‖act n A V x w‖ = ‖x‖ := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [act, LinearIsometryEquiv.norm_map, ih]

theorem act_sub (x y : HN (n + 1)) (w : List (Insertion L)) : ‖act n A V x w - act n A V y w‖ = ‖x - y‖ := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [act, act, ← map_sub, LinearIsometryEquiv.norm_map, ih]

theorem act_append (x : HN (n + 1)) (w w' : List (Insertion L)) : act n A V x (w ++ w') = act n A V (act n A V x w') w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.cons_append, act, act, ih]

variable {n V}

/-- **At one time the insertions of one field add.** -/
theorem latU_add (h1 : ∀ τ, V τ τ = 1) (h2 : ∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ) (τ : ℝ) (v : ℕ) (h k : Test L) (x : HN (n + 1)) :
    latU n A V (τ, v, h) (latU n A V (τ, v, k) x) = latU n A V (τ, v, h + k) x := by
  have e : ∀ y, V τ 0 (V 0 τ y) = y := fun y => by
    have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) (h2 τ 0 τ)
    rw [h1] at this
    exact this
  show V 0 τ (phaseOp (smear L (A τ) n v h) (V τ 0 (V 0 τ (phaseOp (smear L (A τ) n v k) (V τ 0 x))))) =
    V 0 τ (phaseOp (smear L (A τ) n v (h + k)) (V τ 0 x))
  rw [e, phaseOp_add, smear_add]

theorem latU_zero (h1 : ∀ τ, V τ τ = 1) (h2 : ∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ) (τ : ℝ) (v : ℕ) (x : HN (n + 1)) :
    latU n A V (τ, v, (0 : Test L)) x = x := by
  show V 0 τ (phaseOp (smear L (A τ) n v 0) (V τ 0 x)) = x
  rw [smear_zero, phaseOp_zero]
  have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S x) (h2 0 τ 0)
  rw [h1] at this
  exact this

theorem latU_neg (h1 : ∀ τ, V τ τ = 1) (h2 : ∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ) (τ : ℝ) (v : ℕ) (h : Test L) (x : HN (n + 1)) :
    latU n A V (τ, v, h) (latU n A V (τ, v, -h) x) = x := by
  rw [latU_add A h1 h2, add_neg_cancel, latU_zero A h1 h2]

theorem latU_sub (h1 : ∀ τ, V τ τ = 1) (h2 : ∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ) (τ : ℝ) (v : ℕ) (h f : Test L) (x : HN (n + 1)) :
    ‖latU n A V (τ, v, h) x - latU n A V (τ, v, f) x‖ = ‖latU n A V (τ, v, h - f) x - x‖ := by
  have e : latU n A V (τ, v, h) x = latU n A V (τ, v, f) (latU n A V (τ, v, h - f) x) := by
    rw [latU_add A h1 h2, add_sub_cancel]
  rw [e, ← map_sub, LinearIsometryEquiv.norm_map]

/-- The insertion with a small test function is close to the identity. -/
theorem latU_sub_le (h1 : ∀ τ, V τ τ = 1) (h2 : ∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ) (hL : 0 ≤ L) (τ : ℝ) (v : ℕ) (h : Test L) {δ : ℝ}
    (hδ : ∀ x, |h.1 x| ≤ δ) (x : HN (n + 1)) : ‖latU n A V (τ, v, h) x - x‖ ≤ L * δ * ‖(A τ n v).1‖ * ‖x‖ := by
  have e : x = V 0 τ (V τ 0 x) := by
    have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S x) (h2 0 τ 0)
    rw [h1] at this
    exact this.symm
  have e2 : latU n A V (τ, v, h) x - x = V 0 τ (phaseOp (smear L (A τ) n v h) (V τ 0 x) - V τ 0 x) := by
    rw [map_sub, ← e]; rfl
  rw [e2, LinearIsometryEquiv.norm_map]
  refine (norm_phaseOp_sub_le _ (abs_smear_le hL (A τ) n v h hδ) _).trans (le_of_eq ?_)
  rw [LinearIsometryEquiv.norm_map]

/-- **At a fixed number of points the insertions are strongly continuous in the time**, when the observable does not depend on it. -/
theorem insertion_continuous (h1 : ∀ τ, V τ τ = 1) (h2 : ∀ ρ σ τ, V τ σ * V σ ρ = V τ ρ) (h3 : ∀ σ x, Continuous fun τ => V τ σ x)
    (B : ℕ → ℕ → Obs) (v : ℕ) (h : Test L) (x : HN (n + 1)) : Continuous fun τ => latU n (fun _ => B) V (τ, v, h) x := by
  rw [continuous_iff_continuousAt]
  intro τ
  -- `V 0 τ'` is strongly continuous because it is the inverse of `V τ' 0`
  have e : ∀ σ y, V 0 σ (V σ 0 y) = y := fun σ y => by
    have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) (h2 0 σ 0)
    rw [h1] at this
    exact this
  set z := latU n (fun _ => B) V (τ, v, h) x with hz
  have e1 : ∀ σ, ‖latU n (fun _ => B) V (σ, v, h) x - z‖ = ‖phaseU (smear L B n v h) (V σ 0 x) - V σ 0 z‖ := fun σ => by
    have : latU n (fun _ => B) V (σ, v, h) x - z = V 0 σ (phaseU (smear L B n v h) (V σ 0 x) - V σ 0 z) := by
      rw [map_sub, e]; rfl
    rw [this, LinearIsometryEquiv.norm_map]
  have c : Continuous fun σ => ‖phaseU (smear L B n v h) (V σ 0 x) - V σ 0 z‖ :=
    (((phaseU (smear L B n v h)).continuous.comp (h3 0 x)).sub (h3 0 z)).norm
  have c0 := c.tendsto τ
  rw [← e1, hz, sub_self, norm_zero] at c0
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  exact c0.congr fun σ => (e1 σ).symm

end one

/-! ## 2. The uniform bounds -/

section bounds

variable {ι : Type*} (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (ω : ∀ n, ι → HN (n + 1))

variable (L) in
/-- **The insertions are continuous in the time, uniformly in the number of points.** -/
def UniformTimes : Prop := ∀ (i : ι) (w : List (Insertion L)) (v : ℕ) (h : Test L) (τ η : ℝ), 0 < η → ∃ δ : ℝ, 0 < δ ∧
  ∀ᶠ n in atTop, ∀ τ', |τ' - τ| < δ →
    ‖latU n A (V n) (τ', v, h) (act n A (V n) (ω n i) w) - latU n A (V n) (τ, v, h) (act n A (V n) (ω n i) w)‖ ≤ η

variable (L) in
/-- The insertions are continuous in the test function, uniformly in the number of points. -/
def UniformTests : Prop := ∀ (i : ι) (w : List (Insertion L)) (v : ℕ) (τ η : ℝ), 0 < η → ∃ (r : ℕ) (δ : ℝ), 0 < δ ∧
  ∀ᶠ n in atTop, ∀ h : Test L, Test.Small r δ h →
    ‖latU n A (V n) (τ, v, h) (act n A (V n) (ω n i) w) - act n A (V n) (ω n i) w‖ ≤ η

/-- A countable set of starting vectors is dense in all of them, uniformly in the number of points. -/
def SeedsDense : Prop := ∃ S : Set ι, S.Countable ∧ ∀ i (η : ℝ), 0 < η → ∃ s ∈ S, ∀ᶠ n in atTop, ‖ω n i - ω n s‖ ≤ η

/-- One starting vector for every number of points. -/
theorem seedsDense_of_countable [Countable ι] : SeedsDense ω :=
  ⟨univ, countable_univ, fun i η hη => ⟨i, mem_univ _, Eventually.of_forall fun n => by rw [sub_self, norm_zero]; exact hη.le⟩⟩

variable {A V ω}

/-- The laws of the lattice evolutions that are used below. -/
def Laws (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) : Prop :=
  (∀ n τ, V n τ τ = 1) ∧ ∀ n ρ σ τ, V n τ σ * V n σ ρ = V n τ ρ

theorem laws_of_flow {κ : Type*} {T : WaveSystem κ} {g c : ℕ → ℝ → ℝ} (hV : ∀ n, IsLatticeFlow T L g c n (V n)) : Laws V :=
  ⟨fun n => (hV n).refl, fun n => (hV n).comp⟩

/-- **Insertions bounded uniformly in the number of points give `UniformTests`.** -/
theorem uniformTests_of_bounded (hV : Laws V) (hL : 0 < L) (hω : ∀ n i, ‖ω n i‖ ≤ 1) (hA : ∀ τ v, ∃ C, ∀ n, ‖(A τ n v).1‖ ≤ C) :
    UniformTests L A V ω := fun i w v τ η hη => by
  obtain ⟨C, hC⟩ := hA τ v
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨0, η / (L * (C + 1)), by positivity, Eventually.of_forall fun n h hh => ?_⟩
  have k1 := latU_sub_le A (hV.1 n) (hV.2 n) hL.le τ v h (fun x => by simpa using hh 0 le_rfl x) (act n A (V n) (ω n i) w)
  rw [norm_act] at k1
  refine k1.trans ?_
  have k2 : L * (η / (L * (C + 1))) * ‖(A τ n v).1‖ * ‖ω n i‖ ≤ L * (η / (L * (C + 1))) * C * 1 := by
    have := hC n; have := hω n i; gcongr
  refine k2.trans ?_
  have k3 : L * (η / (L * (C + 1))) * C * 1 = η * (C / (C + 1)) := by field_simp
  rw [k3]
  exact mul_le_of_le_one_right hη.le (div_le_one_of_le₀ (by linarith) (by positivity))

/-- **Only large numbers of points count in `UniformTimes`**: at each one the insertions are continuous, so the bound for all large `n` gives a bound
for all `n`. -/
theorem uniformTimes_all {B : ℕ → ℕ → Obs} (hV : Laws V) (hc : ∀ n σ x, Continuous fun τ => V n τ σ x) (H : UniformTimes L (fun _ => B) V ω)
    (i : ι) (w : List (Insertion L)) (v : ℕ) (h : Test L) (τ : ℝ) {η : ℝ} (hη : 0 < η) : ∃ δ : ℝ, 0 < δ ∧ ∀ n τ', |τ' - τ| < δ →
      ‖latU n (fun _ => B) (V n) (τ', v, h) (act n (fun _ => B) (V n) (ω n i) w) -
        latU n (fun _ => B) (V n) (τ, v, h) (act n (fun _ => B) (V n) (ω n i) w)‖ ≤ η := by
  obtain ⟨δ, h1, h2⟩ := H i w v h τ η hη
  obtain ⟨M, hM⟩ := eventually_atTop.1 h2
  have h3 : ∀ n, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ τ', |τ' - τ| < ρ → ‖latU n (fun _ => B) (V n) (τ', v, h) (act n (fun _ => B) (V n) (ω n i) w) -
      latU n (fun _ => B) (V n) (τ, v, h) (act n (fun _ => B) (V n) (ω n i) w)‖ ≤ η := fun n => by
    have k := (insertion_continuous (hV.1 n) (hV.2 n) (hc n) B v h (act n (fun _ => B) (V n) (ω n i) w)).tendsto τ
    obtain ⟨ρ, k1, k2⟩ := Metric.tendsto_nhds_nhds.1 k η hη
    filter_upwards [Ioo_mem_nhdsGT k1] with ρ' k3 τ' k4
    rw [← dist_eq_norm]
    exact (k2 (by rw [Real.dist_eq]; exact k4.trans k3.2)).le
  obtain ⟨ρ, k1, k2⟩ := (((Finset.range M).eventually_all.2 fun n _ => h3 n).and self_mem_nhdsWithin).exists
  refine ⟨min δ ρ, lt_min h1 k2, fun n τ' hτ => ?_⟩
  rcases lt_or_ge n M with hn | hn
  · exact k1 n (Finset.mem_range.2 hn) τ' (hτ.trans_le (min_le_right _ _))
  · exact hM n hn τ' (hτ.trans_le (min_le_left _ _))

/-! ## 3. Compactness -/

/-- The insertions at times in `R` with test functions in `S`. -/
def insertions (R : Set ℝ) (S : Set (Test L)) : Set (Insertion L) := R ×ˢ (univ ×ˢ S)

/-- **Every product of insertions is close, uniformly for large `n`, to one from a countable set.** -/
theorem act_approx (hV : Laws V) (HT : UniformTimes L A V ω) (HF : UniformTests L A V ω) {R : Set ℝ} (hR : Dense R) {S : Set (Test L)}
    (hS : ∀ (h : Test L) (r : ℕ) (δ : ℝ), 0 < δ → ∃ s ∈ S, Test.Small r δ (h - s)) (i : ι) (w : List (Insertion L)) :
    ∀ η : ℝ, 0 < η → ∃ u : List (Insertion L), (∀ a ∈ u, a ∈ insertions R S) ∧
      ∀ᶠ n in atTop, ‖act n A (V n) (ω n i) w - act n A (V n) (ω n i) u‖ ≤ η := by
  induction w with
  | nil => exact fun η hη => ⟨[], by simp, Eventually.of_forall fun n => by rw [sub_self, norm_zero]; exact hη.le⟩
  | cons a w ih =>
    intro η hη
    obtain ⟨τ, v, h⟩ := a
    obtain ⟨u, h1, h2⟩ := ih (η / 3) (by positivity)
    -- first the time, then the test function at the new time
    obtain ⟨δ, k1, k2⟩ := HT i w v h τ (η / 3) (by positivity)
    obtain ⟨τ', hτ', hR'⟩ := Metric.dense_iff.1 hR τ δ k1
    rw [Metric.mem_ball, Real.dist_eq] at hτ'
    obtain ⟨r, δ', k3, k4⟩ := HF i w v τ' (η / 3) (by positivity)
    obtain ⟨f, hf, k5⟩ := hS h r δ' k3
    refine ⟨(τ', v, f) :: u, fun a ha => ?_, ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨hR', mem_univ _, hf⟩
      · exact h1 a ha
    · filter_upwards [h2, k2, k4] with n e1 e2 e3
      have m1 := e2 τ' hτ'
      have m2 := e3 (h - f) k5
      rw [← latU_sub A (hV.1 n) (hV.2 n)] at m2
      have m3 : ‖latU n A (V n) (τ', v, f) (act n A (V n) (ω n i) w) - latU n A (V n) (τ', v, f) (act n A (V n) (ω n i) u)‖ ≤ η / 3 := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]; exact e1
      show ‖latU n A (V n) (τ, v, h) (act n A (V n) (ω n i) w) - latU n A (V n) (τ', v, f) (act n A (V n) (ω n i) u)‖ ≤ η
      rw [norm_sub_rev] at m1
      have m4 := norm_sub_le_norm_sub_add_norm_sub (latU n A (V n) (τ, v, h) (act n A (V n) (ω n i) w))
        (latU n A (V n) (τ', v, h) (act n A (V n) (ω n i) w)) (latU n A (V n) (τ', v, f) (act n A (V n) (ω n i) u))
      have m5 := norm_sub_le_norm_sub_add_norm_sub (latU n A (V n) (τ', v, h) (act n A (V n) (ω n i) w))
        (latU n A (V n) (τ', v, f) (act n A (V n) (ω n i) w)) (latU n A (V n) (τ', v, f) (act n A (V n) (ω n i) u))
      linarith

/-- **Compactness for time-dependent couplings.** Under the uniform bounds, along every sequence of lattices there is a subsequence along which the
correlations of all products of insertions, at all times and with all test functions, converge. -/
theorem exists_subseq_act (hL : 0 < L) (hV : Laws V) (hω : ∀ n i, ‖ω n i‖ ≤ 1) (HT : UniformTimes L A V ω) (HF : UniformTests L A V ω)
    (HS : SeedsDense ω) {p : ℕ → ℕ} (hp : StrictMono p) : ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ K : ι × List (Insertion L) → ι × List (Insertion L) → ℂ, ∀ i j, Tendsto (fun n =>
        ⟪act (p (q n)) A (V (p (q n))) (ω (p (q n)) i.1) i.2, act (p (q n)) A (V (p (q n))) (ω (p (q n)) j.1) j.2⟫_ℂ) atTop (𝓝 (K i j)) := by
  obtain ⟨S, hSc, hS⟩ := exists_countable_tests hL
  obtain ⟨S₀, h0c, h0⟩ := HS
  have hlc : (insertions (range ((↑) : ℚ → ℝ)) S).Countable := (countable_range _).prod (countable_univ.prod hSc)
  have hW : {u : List (Insertion L) | ∀ a ∈ u, a ∈ insertions (range ((↑) : ℚ → ℝ)) S}.Countable := by
    have := hlc.to_subtype
    rw [← Set.range_list_map_coe]
    exact countable_range _
  refine exists_subseq_gram (fun n (i : ι × List (Insertion L)) => act n A (V n) (ω n i.1) i.2)
    (fun n i => by rw [norm_act]; exact hω n i.1) (h0c.prod hW) (fun i η hη => ?_) hp.tendsto_atTop
  obtain ⟨s, hs, h1⟩ := h0 i.1 (η / 2) (half_pos hη)
  obtain ⟨u, hu, h2⟩ := act_approx hV HT HF Rat.denseRange_cast hS s i.2 (η / 2) (half_pos hη)
  refine ⟨(s, u), ⟨hs, hu⟩, ?_⟩
  filter_upwards [h1, h2] with n e1 e2
  rw [← act_sub n A (V n) _ _ i.2] at e1
  have := norm_sub_le_norm_sub_add_norm_sub (act n A (V n) (ω n i.1) i.2) (act n A (V n) (ω n s) i.2) (act n A (V n) (ω n s) u)
  linarith

end bounds

/-! ## 4. Rotations -/

/-- An insertion moved along the circle by `a`. -/
def turn (a : ℝ) (b : Insertion L) : Insertion L := (b.1, b.2.1, Test.shift a b.2.2)

theorem turn_turn (a b : ℝ) (w : List (Insertion L)) : (w.map (turn a)).map (turn b) = w.map (turn (a + b)) := by
  rw [List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, turn]
  congr 2
  exact Subtype.ext (funext fun x => congrArg l.2.2.1 (by ring))

theorem turn_zero (w : List (Insertion L)) : w.map (turn 0) = w := by
  conv_rhs => rw [← List.map_id w]
  refine List.map_congr_left fun l _ => ?_
  simp only [turn, id]
  congr 2
  exact Subtype.ext (funext fun x => congrArg l.2.2.1 (sub_zero x))

section rot

variable {n : ℕ} {A : ℝ → ℕ → ℕ → Obs} {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
  (ht : ∀ τ σ x, V τ σ (RN (finRotate (n + 1)) x) = RN (finRotate (n + 1)) (V τ σ x))
include ht

/-- Moving the insertions by the spacing is moving the points by one step. -/
theorem act_shift (x : HN (n + 1)) (w : List (Insertion L)) :
    act n A V (RN (finRotate (n + 1)) x) (w.map (turn (L / (n + 1)))) = RN (finRotate (n + 1)) (act n A V x w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons, act, ih]
    show V 0 a.1 (phaseOp (smear L (A a.1) n a.2.1 (Test.shift (L / (n + 1)) a.2.2)) (V a.1 0 (RN (finRotate (n + 1)) _))) =
      RN (finRotate (n + 1)) (V 0 a.1 (phaseOp (smear L (A a.1) n a.2.1 a.2.2) (V a.1 0 _)))
    rw [ht, phaseOp_shift (N := n + 1) (smear_shift (A a.1) n a.2.1 a.2.2), ht]

/-- **The correlations are invariant under the rotation by every multiple of the lattice spacing**, for starting vectors that are. -/
theorem act_shift_int {x y : HN (n + 1)} (hx : RN (finRotate (n + 1)) x = x) (hy : RN (finRotate (n + 1)) y = y) (k : ℤ)
    (w w' : List (Insertion L)) :
    ⟪act n A V x (w.map (turn (k * (L / (n + 1))))), act n A V y (w'.map (turn (k * (L / (n + 1)))))⟫_ℂ = ⟪act n A V x w, act n A V y w'⟫_ℂ := by
  have hnat : ∀ (j : ℕ) (w w' : List (Insertion L)), ⟪act n A V x (w.map (turn (j * (L / (n + 1))))),
      act n A V y (w'.map (turn (j * (L / (n + 1)))))⟫_ℂ = ⟪act n A V x w, act n A V y w'⟫_ℂ := by
    intro j
    induction j with
    | zero => intro w w'; simp only [Nat.cast_zero, zero_mul, turn_zero]
    | succ j ih =>
      intro w w'
      have e : ((j + 1 : ℕ) : ℝ) * (L / (n + 1)) = j * (L / (n + 1)) + L / (n + 1) := by push_cast; ring
      have h1 := act_shift ht (A := A) x (w.map (turn (j * (L / (n + 1)))))
      have h2 := act_shift ht (A := A) y (w'.map (turn (j * (L / (n + 1)))))
      rw [hx] at h1
      rw [hy] at h2
      rw [e, ← turn_turn, ← turn_turn, h1, h2, LinearIsometry.inner_map_map, ih]
  rcases Int.eq_nat_or_neg k with ⟨j, rfl | rfl⟩
  · exact_mod_cast hnat j w w'
  · have h1 := hnat j (w.map (turn (((-(j : ℤ) : ℤ) : ℝ) * (L / (n + 1))))) (w'.map (turn (((-(j : ℤ) : ℤ) : ℝ) * (L / (n + 1)))))
    have e : (((-(j : ℤ) : ℤ) : ℝ) * (L / (n + 1))) + j * (L / (n + 1)) = 0 := by push_cast; ring
    rw [turn_turn, turn_turn, e, turn_zero, turn_zero] at h1
    exact h1.symm

end rot

/-- **The state of lowest energy is invariant under the translation**, with no phase: its modulus is a state of lowest energy too. -/
theorem RN_vac_eq {κ : Type*} (T : WaveSystem κ) (N : ℕ) [NeZero N] {ε : ℝ} (hε : 0 ≤ ε) :
    RN (finRotate N) (vac T N hε) = vac T N hε := by
  obtain ⟨c, hc, h1⟩ := RN_vac T N hε
  have hab : RN (finRotate N) (absV (vac T N hε)) = absV (vac T N hε) := by
    refine Lp.ext ?_
    have h2 := (mp_perm (finRotate N)).quasiMeasurePreserving.ae (absV_ae (vac T N hε))
    have h3 : (RN (finRotate N) (vac T N hε) : (Fin N → ℍ) → ℂ) =ᵐ[muN N] fun z => c * vac T N hε z := by
      rw [h1]; exact Lp.coeFn_smul c _
    filter_upwards [RN_ae (finRotate N) (absV (vac T N hε)), h2, absV_ae (vac T N hε), RN_ae (finRotate N) (vac T N hε), h3]
      with z a b d e f
    rw [a, b, d]
    have : ‖vac T N hε (z ∘ finRotate N)‖ = ‖vac T N hε z‖ := by rw [← e, f, norm_mul, hc, one_mul]
    rw [this]
  obtain ⟨d, hd, h2⟩ := vac_unique T N hε ((isGround_vac T N hε).abs hε) (by rw [norm_absV, norm_vac])
  have hd0 : d ≠ 0 := fun h => by rw [h, norm_zero] at hd; exact zero_ne_one hd
  rw [h2, map_smul] at hab
  exact smul_right_injective _ hd0 hab

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.uniformTests_of_bounded
#print axioms RH.GravityLaw.RootIILimit.uniformTimes_all
#print axioms RH.GravityLaw.RootIILimit.exists_subseq_act
#print axioms RH.GravityLaw.RootIILimit.act_shift_int
#print axioms RH.GravityLaw.RootIILimit.RN_vac_eq
