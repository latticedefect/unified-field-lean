import Vendor.Whole.Dec30.EinsteinLimit.Vacuum
import Vendor.Whole.Dec30.EinsteinLimit.EnergyFollow
import Vendor.Whole.Dec30.EinsteinLimit.OnlyPde

/-!
# Superpositions of universes are mixtures

Tom, 2026-12-31: "Superpositions", item 3 of `dag/plans/2026-12-31_openai_dec31_list.md`. The idea is from OpenAI's "Newtonian explosions and superlinear escape in the semiclassical limit" (Theorem 1.1 and after): the classical limit starts from any probability on the classical states, and pure states reach it, superposed with the square roots of the weights. Here it is for the universes of Root II. No hypothesis.

`RH.GravityLaw.EinsteinLimit.Follows`: unit states of bounded energy of the quantum lattice whose fields, as `ħ → 0`, take the values of one metric.

* **`orthogonal`**: states that follow two metrics which some field tells apart become orthogonal as `ħ → 0`. `apart_of_ne`: some field tells them apart as soon as at one place, at one time, the two metrics are two different points of the table.
* **`superposition`**: let `x_i` follow different metrics, and `Σ |a_i|² = 1`. Then the superposition `Σ a_i x_i`, made of length one, is a state of bounded energy whose fields have in the limit the mean `Σ |a_i|² e^{iΦ_i}` over the metrics (`FollowsMix`). **The phases of the `a_i` are not seen**: only `|a_i|²` is left.
* **`not_one_universe`**: with two `a_i ≠ 0` it follows no single metric.
* **`rootII_mix`**: on the lattices of `rootIIJoint`, every finite probability on Gowdy solutions of Einstein's equations in the table, different from each other, is followed by one pure state for each `ħ`.

**Why.** `e^{iΦ}` is unitary. If its mean in a unit state tends to a number `c` of modulus one, the state is nearly an eigenvector with eigenvalue `c` (`near_eigen`), and nearly-eigenvectors with different eigenvalues are nearly orthogonal (`inner_le`). Nothing about gravity is used: it is why the classical world has no superpositions of things that a field can tell apart.

**Triviality check.** Two lines of Hilbert space, and that the energy above the lowest state is a nonnegative quadratic form (`enN_sum_le`). What is new is the statement for Root II: its class of limits is not single metrics but all finite mixtures of them.

**Not here.** Infinite mixtures. The size of what is left between two universes at a small `ħ`. Any choice of one of them: nothing here says that one is found.
-/

set_option autoImplicit false

noncomputable section

namespace RH.UniverseMix

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit RH.GravityLaw.EinsteinLimit

open scoped Topology InnerProductSpace ComplexConjugate

/-! ## 1. Two lines of Hilbert space -/

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **A unit state in which a unitary has a mean near a number of modulus one is nearly an eigenvector.** -/
theorem near_eigen (W : H ≃ₗᵢ[ℂ] H) {x : H} (hx : ‖x‖ = 1) {c : ℂ} (hc : ‖c‖ = 1) : ‖W x - c • x‖ ^ 2 ≤ 2 * ‖⟪x, W x⟫_ℂ - c‖ := by
  have h1 : ‖W x - c • x‖ ^ 2 = 2 * (conj c * (c - ⟪x, W x⟫_ℂ)).re := by
    have e := @norm_sub_sq ℂ H _ _ _ (W x) (c • x)
    rw [W.norm_map, norm_smul, hc, hx, inner_smul_right, ← inner_conj_symm] at e
    have hcc : conj c * c = 1 := by rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
    rw [e, mul_sub, hcc]
    simp only [RCLike.re_to_complex, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [h1]
  have h2 : (conj c * (c - ⟪x, W x⟫_ℂ)).re ≤ ‖⟪x, W x⟫_ℂ - c‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj, hc, one_mul, norm_sub_rev]
  linarith

/-- **Near eigenvectors with different eigenvalues are nearly orthogonal.** -/
theorem inner_le (W : H ≃ₗᵢ[ℂ] H) {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {c d : ℂ} (hc : ‖c‖ = 1) : ‖1 - conj c * d‖ * ‖⟪x, y⟫_ℂ‖ ≤ ‖W x - c • x‖ + ‖W y - d • y‖ := by
  have e : (1 - conj c * d) * ⟪x, y⟫_ℂ = ⟪W x - c • x, W y⟫_ℂ + ⟪c • x, W y - d • y⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right, W.inner_map_map, inner_smul_left, inner_smul_right, inner_smul_left]; ring
  rw [← norm_mul, e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_inner_le_norm _ _).trans ?_) ((norm_inner_le_norm _ _).trans ?_))
  · rw [W.norm_map, hy, mul_one]
  · rw [norm_smul, hc, hx, one_mul, one_mul]

theorem inner_near (W : H ≃ₗᵢ[ℂ] H) {x y : H} (hx : ‖x‖ = 1) (d : ℂ) : ‖⟪x, W y⟫_ℂ - d * ⟪x, y⟫_ℂ‖ ≤ ‖W y - d • y‖ := by
  rw [← inner_smul_right, ← inner_sub_right]
  exact (norm_inner_le_norm _ _).trans (by rw [hx, one_mul])
end

/-! ## 2. Universes that a field tells apart -/

/-- The value of `e^{iΦ}` on a metric. -/
def phase (L : ℝ) (f : ℕ → Obs) (τ : ℝ) (v : ℕ) (h : Test L) (P P' : Coord 2 → ℝ) : ℂ := Complex.exp (((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (Gowdy.pt τ θ)) : ℝ) : ℂ) * Complex.I)

theorem norm_phase (L : ℝ) (f : ℕ → Obs) (τ : ℝ) (v : ℕ) (h : Test L) (P P' : Coord 2 → ℝ) : ‖phase L f τ v h P P'‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- **Some field, at some time, tells the two metrics apart.** -/
def SeenApart (L : ℝ) (f : ℕ → Obs) (τ₀ τ₁ : ℝ) (P P' Q Q' : Coord 2 → ℝ) : Prop := ∃ τ ∈ Icc τ₀ τ₁, ∃ v h, phase L f τ v h P P' ≠ phase L f τ v h Q Q'

theorem SeenApart.symm {L : ℝ} {f : ℕ → Obs} {τ₀ τ₁ : ℝ} {P P' Q Q' : Coord 2 → ℝ} (h : SeenApart L f τ₀ τ₁ P P' Q Q') : SeenApart L f τ₀ τ₁ Q Q' P P' := by
  obtain ⟨τ, hτ, v, k, e⟩ := h; exact ⟨τ, hτ, v, k, e.symm⟩

/-- **Two metrics that at one place are two different points of the table are told apart.** -/
theorem apart_of_ne {L : ℝ} (hL : 0 < L) {f : ℕ → Obs} (hf : Separating f) {τ₀ τ₁ τ θ₀ : ℝ} (hτ : τ ∈ Icc τ₀ τ₁) {P P' Q Q' : Coord 2 → ℝ}
    (cP : Continuous fun θ => gowdyPt P P' (Gowdy.pt τ θ)) (cQ : Continuous fun θ => gowdyPt Q Q' (Gowdy.pt τ θ))
    (pP : ∀ θ, gowdyPt P P' (Gowdy.pt τ (θ + L)) = gowdyPt P P' (Gowdy.pt τ θ)) (pQ : ∀ θ, gowdyPt Q Q' (Gowdy.pt τ (θ + L)) = gowdyPt Q Q' (Gowdy.pt τ θ))
    {g k : W} (hg : g • gowdyPt P P' (Gowdy.pt τ θ₀) ∈ tile) (hk : k • gowdyPt Q Q' (Gowdy.pt τ θ₀) ∈ tile) (hne : g • gowdyPt P P' (Gowdy.pt τ θ₀) ≠ k • gowdyPt Q Q' (Gowdy.pt τ θ₀)) : SeenApart L f τ₀ τ₁ P P' Q Q' := by
  obtain ⟨v, hv⟩ := hf _ hg _ hk hne
  rw [(f v).2, (f v).2] at hv
  set D : ℝ → ℝ := fun θ => (f v).1 (gowdyPt P P' (Gowdy.pt τ θ)) - (f v).1 (gowdyPt Q Q' (Gowdy.pt τ θ))
  have c1 := (f v).1.continuous.comp cP
  have c2 := (f v).1.continuous.comp cQ
  have hD : Continuous D := c1.sub c2
  have hp : Function.Periodic D L := fun θ => by simp only [D, pP, pQ]
  by_contra hno
  refine sub_ne_zero.2 hv (eq_zero_of_tests hL hD hp (fun h => ?_) θ₀)
  by_contra hI
  set I := ∫ θ in (0 : ℝ)..L, h.1 θ * D θ
  have hh : Continuous h.1 := h.2.1.continuous
  refine hno ⟨τ, hτ, v, (Real.pi / I) • h, fun he => ?_⟩
  have i1 : ∀ u : ℝ → ℝ, ∫ θ in (0 : ℝ)..L, ((Real.pi / I) • h).1 θ * u θ = Real.pi / I * ∫ θ in (0 : ℝ)..L, h.1 θ * u θ := fun u => by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by show (Real.pi / I * h.1 θ) * u θ = _; ring
  have i2 : (∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt P P' (Gowdy.pt τ θ))) = I + ∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt Q Q' (Gowdy.pt τ θ)) := by
    have hadd := intervalIntegral.integral_add (μ := volume) (f := fun θ => h.1 θ * D θ) (g := fun θ => h.1 θ * (f v).1 (gowdyPt Q Q' (Gowdy.pt τ θ))) ((hh.mul hD).intervalIntegrable 0 L) ((hh.mul c2).intervalIntegrable 0 L)
    refine Eq.trans (intervalIntegral.integral_congr fun θ _ => ?_) hadd
    show h.1 θ * (f v).1 (gowdyPt P P' (Gowdy.pt τ θ)) = h.1 θ * D θ + h.1 θ * (f v).1 (gowdyPt Q Q' (Gowdy.pt τ θ))
    simp only [D]; ring
  unfold phase at he
  rw [i1, i1, i2, mul_add, div_mul_cancel₀ _ hI] at he
  push_cast at he
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I] at he
  have h0 := Complex.exp_ne_zero ((Real.pi : ℂ) / (I : ℂ) * ((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt Q Q' (Gowdy.pt τ θ)) : ℝ) : ℂ) * Complex.I)
  refine h0 ?_
  have h2 : (2 : ℂ) * Complex.exp ((Real.pi : ℂ) / (I : ℂ) * ((∫ θ in (0 : ℝ)..L, h.1 θ * (f v).1 (gowdyPt Q Q' (Gowdy.pt τ θ)) : ℝ) : ℂ) * Complex.I) = 0 := by linear_combination -he
  exact (mul_eq_zero.1 h2).resolve_left two_ne_zero

/-! ## 3. Orthogonal universes -/

section
variable {κ : Type*} {T : WaveSystem κ} {L : ℝ} {f : ℕ → Obs} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {N : ℝ → ℕ} {τ₀ τ₁ : ℝ}

/-- The field on the lattice. -/
abbrev WW (T : WaveSystem κ) (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ) (ħ τ : ℝ) (v : ℕ) (h : Test L) : HN (N ħ + 1) ≃ₗᵢ[ℂ] HN (N ħ + 1) := (latGowdy T L ħ (N ħ) f (V ħ (N ħ))).W τ v h

/-- Such states are nearly eigenvectors of every field. -/
theorem eigen_limit {x : ∀ ħ, HN (N ħ + 1)} {P P' : Coord 2 → ℝ} (hx : Follows T L f V N x P P' τ₀ τ₁) {τ : ℝ} (hτ : τ ∈ Icc τ₀ τ₁) (v : ℕ) (h : Test L) :
    Tendsto (fun ħ => ‖WW T L f V N ħ τ v h (x ħ) - phase L f τ v h P P' • x ħ‖) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (tendsto_iff_norm_sub_tendsto_zero.1 (hx.fields τ hτ v h)).const_mul 2
  rw [mul_zero] at h1
  have h2 := h1.sqrt
  rw [Real.sqrt_zero] at h2
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h2
  filter_upwards [self_mem_nhdsWithin] with ħ hħ
  exact Real.le_sqrt_of_sq_le (near_eigen _ (hx.unit ħ hħ) (norm_phase _ _ _ _ _ _ _))

/-- **States that follow metrics which a field tells apart become orthogonal as `ħ → 0`.** -/
theorem orthogonal {x y : ∀ ħ, HN (N ħ + 1)} {P P' Q Q' : Coord 2 → ℝ} (hx : Follows T L f V N x P P' τ₀ τ₁) (hy : Follows T L f V N y Q Q' τ₀ τ₁)
    (ha : SeenApart L f τ₀ τ₁ P P' Q Q') : Tendsto (fun ħ => ⟪x ħ, y ħ⟫_ℂ) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨τ, hτ, v, h, hne⟩ := ha
  set c := phase L f τ v h P P'
  set d := phase L f τ v h Q Q'
  have hc : ‖c‖ = 1 := norm_phase _ _ _ _ _ _ _
  have hδ : 0 < ‖1 - conj c * d‖ := norm_pos_iff.2 fun h0 => hne (by
    have hcc : c * conj c = 1 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; norm_num
    linear_combination c * h0 + d * hcc)
  have h1 := ((eigen_limit hx hτ v h).add (eigen_limit hy hτ v h)).div_const ‖1 - conj c * d‖
  rw [add_zero, zero_div] at h1
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [self_mem_nhdsWithin] with ħ hħ
  rw [le_div_iff₀ hδ, mul_comm]
  exact inner_le _ (hx.unit ħ hħ) (hy.unit ħ hħ) hc

/-! ## 4. The energy of a superposition -/

theorem enN_add_le (T : WaveSystem κ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (p q : QN (n + 1)) : enN T n ε (p + q) ≤ 2 * enN T n ε p + 2 * enN T n ε q := by
  have h0 := enN_nonneg T n hε (p - q)
  have h1 := parallelogram_law_with_norm ℂ (embN (n + 1) p) (embN (n + 1) q)
  have e : enN T n ε (p + q) + enN T n ε (p - q) = 2 * enN T n ε p + 2 * enN T n ε q := by
    simp only [enN_eq, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, Complex.add_re, Complex.sub_re]
    linear_combination (-(1 + lamN T (n + 1) 0 ε)) * h1
  linarith

theorem enN_smul (T : WaveSystem κ) (n : ℕ) (ε : ℝ) (a : ℂ) (q : QN (n + 1)) : enN T n ε (a • q) = ‖a‖ ^ 2 * enN T n ε q := by
  rw [enN, enN, energyN_smul, map_smul, norm_smul]; ring

theorem enN_sum_le (T : WaveSystem κ) (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) {ι : Type*} (s : Finset ι) (q : ι → QN (n + 1)) : enN T n ε (∑ i ∈ s, q i) ≤ 2 ^ s.card * ∑ i ∈ s, enN T n ε (q i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := enN_smul T n ε (0 : ℂ) (0 : QN (n + 1))
    rw [zero_smul] at h
    simp only [Finset.sum_empty, Finset.card_empty, mul_zero]
    rw [h]; simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
    have h1 := enN_add_le T n hε (q i) (∑ j ∈ s, q j)
    have h2 := enN_nonneg T n hε (q i)
    have h3 : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ one_le_two
    nlinarith [mul_le_mul_of_nonneg_right h3 h2]

/-- The rate of the evolution is not negative. -/
theorem rate_sign {L : ℝ} (hL : 0 < L) : ∀ ħ : ℝ, 0 < ħ → ∀ (n : ℕ) (τ : ℝ), 0 ≤ ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n τ := fun ħ hħ n τ => by
  refine mul_nonneg hħ.le (mul_nonneg (Real.exp_pos _).le ?_)
  unfold scaleL; positivity

/-! ## 5. Superpositions -/

/-- **States that follow a mixture**: unit states of bounded energy whose fields have in the limit the mean over the metrics with the weights `w`. -/
structure FollowsMix (T : WaveSystem κ) (L : ℝ) (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ) {ι : Type*} [Fintype ι] (x : ∀ ħ, HN (N ħ + 1)) (w : ι → ℝ) (P P' : ι → Coord 2 → ℝ) (τ₀ τ₁ : ℝ) : Prop where
  unit : ∀ ħ, 0 < ħ → ‖x ħ‖ = 1
  energy : ∃ E : ℝ, ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ τ ∈ Icc τ₀ τ₁, EnergyLe T L ħ (N ħ) τ E (V ħ (N ħ) τ 0 (x ħ))
  fields : ∀ τ ∈ Icc τ₀ τ₁, ∀ (v : ℕ) (h : Test L), Tendsto (fun ħ => ⟪x ħ, WW T L f V N ħ τ v h (x ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (∑ i, (w i : ℂ) * phase L f τ v h (P i) (P' i)))

variable {ι : Type*} [Fintype ι] {x : ι → ∀ ħ, HN (N ħ + 1)} {P P' : ι → Coord 2 → ℝ}

/-- The superposition, before it is made of length one. -/
def sup (a : ι → ℂ) (x : ι → ∀ ħ, HN (N ħ + 1)) (ħ : ℝ) : HN (N ħ + 1) := ∑ i, a i • x i ħ

open Classical in
/-- The superposition made of length one. -/
def unitSup [Nonempty ι] (a : ι → ℂ) (x : ι → ∀ ħ, HN (N ħ + 1)) (ħ : ℝ) : HN (N ħ + 1) := if sup a x ħ = 0 then x (Classical.arbitrary ι) ħ else ((‖sup a x ħ‖⁻¹ : ℝ) : ℂ) • sup a x ħ

omit [Fintype ι] in
/-- The matrix element between two of the states. -/
theorem element (hx : ∀ i, Follows T L f V N (x i) (P i) (P' i) τ₀ τ₁) (ha : ∀ i j, i ≠ j → SeenApart L f τ₀ τ₁ (P i) (P' i) (P j) (P' j)) (i j : ι) [Decidable (i = j)] :
    Tendsto (fun ħ => ⟪x i ħ, x j ħ⟫_ℂ) (𝓝[>] 0) (𝓝 (if i = j then 1 else 0)) ∧
    ∀ τ ∈ Icc τ₀ τ₁, ∀ v h, Tendsto (fun ħ => ⟪x i ħ, WW T L f V N ħ τ v h (x j ħ)⟫_ℂ) (𝓝[>] 0) (𝓝 (if i = j then phase L f τ v h (P j) (P' j) else 0)) := by
  have h1 : Tendsto (fun ħ => ⟪x i ħ, x j ħ⟫_ℂ) (𝓝[>] 0) (𝓝 (if i = j then 1 else 0)) := by
    split_ifs with h
    · subst h
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ħ hħ
      rw [inner_self_eq_norm_sq_to_K, (hx i).unit ħ hħ]; simp
    · exact orthogonal (hx i) (hx j) (ha i j h)
  refine ⟨h1, fun τ hτ v h => ?_⟩
  have h2 : Tendsto (fun ħ => ⟪x i ħ, WW T L f V N ħ τ v h (x j ħ)⟫_ℂ - phase L f τ v h (P j) (P' j) * ⟪x i ħ, x j ħ⟫_ℂ) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (eigen_limit (hx j) hτ v h)
    filter_upwards [self_mem_nhdsWithin] with ħ hħ
    exact inner_near _ ((hx i).unit ħ hħ) _
  have h3 := h2.add (h1.const_mul (phase L f τ v h (P j) (P' j)))
  simp only [sub_add_cancel, zero_add] at h3
  convert h3 using 2
  split_ifs <;> simp

theorem sum_limit {F : ι → ι → ℝ → ℂ} {c : ι → ℂ} [DecidableEq ι] (a : ι → ℂ) (h : ∀ i j, Tendsto (F i j) (𝓝[>] 0) (𝓝 (if i = j then c j else 0))) :
    Tendsto (fun ħ => ∑ i, ∑ j, conj (a i) * (a j * F i j ħ)) (𝓝[>] 0) (𝓝 (∑ i, ((‖a i‖ ^ 2 : ℝ) : ℂ) * c i)) := by
  have h1 := tendsto_finsetSum (Finset.univ : Finset ι) fun i _ => tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => ((h i j).const_mul (a j)).const_mul (conj (a i))
  convert h1 using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [if_neg (Ne.symm hj)]; simp) (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, ← mul_assoc, mul_comm (conj (a i)), Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem norm_sup (hx : ∀ i, Follows T L f V N (x i) (P i) (P' i) τ₀ τ₁) (ha : ∀ i j, i ≠ j → SeenApart L f τ₀ τ₁ (P i) (P' i) (P j) (P' j)) {a : ι → ℂ} (h1 : ∑ i, ‖a i‖ ^ 2 = 1) :
    Tendsto (fun ħ => ‖sup a x ħ‖) (𝓝[>] 0) (𝓝 1) := by
  classical
  have h := sum_limit (c := fun _ => 1) a fun i j => (element hx ha i j).1
  have e : ∀ ħ, ∑ i, ∑ j, conj (a i) * (a j * ⟪x i ħ, x j ħ⟫_ℂ) = ((‖sup a x ħ‖ ^ 2 : ℝ) : ℂ) := fun ħ => by
    refine Eq.trans ?_ ((inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (sup a x ħ)).trans (by push_cast; rfl))
    rw [sup, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_sum]; exact Finset.sum_congr rfl fun j _ => by rw [inner_smul_left, inner_smul_right]
  simp only [e, mul_one] at h
  rw [← Complex.ofReal_sum, h1] at h
  have h2 := (Complex.continuous_re.tendsto _).comp h
  have h3 := h2.sqrt
  convert h3 using 1
  · funext ħ
    show _ = √((((‖sup a x ħ‖ ^ 2 : ℝ) : ℂ)).re)
    rw [Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]
  · simp

/-- **A superposition of universes is a mixture of them.** The weights are `|a_i|²`; the phases of the `a_i` are not in the limit. -/
theorem superposition [Nonempty ι] (hrate : ∀ ħ, 0 < ħ → ∀ n τ, 0 ≤ ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n τ) (hx : ∀ i, Follows T L f V N (x i) (P i) (P' i) τ₀ τ₁)
    (ha : ∀ i j, i ≠ j → SeenApart L f τ₀ τ₁ (P i) (P' i) (P j) (P' j)) {a : ι → ℂ} (h1 : ∑ i, ‖a i‖ ^ 2 = 1) : FollowsMix T L f V N (unitSup a x) (fun i => ‖a i‖ ^ 2) P P' τ₀ τ₁ := by
  classical
  have hn := norm_sup hx ha h1
  have hne : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 1 / 2 < ‖sup a x ħ‖ := hn.eventually (lt_mem_nhds (by norm_num))
  have hu : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), unitSup a x ħ = ((‖sup a x ħ‖⁻¹ : ℝ) : ℂ) • sup a x ħ := hne.mono fun ħ h => if_neg fun h0 => by rw [h0, norm_zero] at h; linarith
  refine ⟨fun ħ hħ => ?_, ?_, fun τ hτ v h => ?_⟩
  · unfold unitSup
    split_ifs with h0
    · exact (hx _).unit ħ hħ
    · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  · choose E hE using fun i => (hx i).energy
    refine ⟨4 * (2 ^ (Finset.univ : Finset ι).card * ∑ i, ‖a i‖ ^ 2 * E i), ?_⟩
    filter_upwards [hne, hu, eventually_all.2 hE, self_mem_nhdsWithin] with ħ h2 h3 h4 hħ τ hτ
    choose q hq hle using fun i => h4 i τ hτ
    set b := ‖sup a x ħ‖⁻¹
    have hb : b ^ 2 ≤ 4 := by
      have hb0 : 0 ≤ b := inv_nonneg.2 (norm_nonneg _)
      have hb2 : b ≤ 2 := by rw [show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]; exact inv_anti₀ (by norm_num) h2.le
      nlinarith
    have hε := eps_nonneg (gRen (fun _ _ => 1) ħ) (N ħ) τ
    refine ⟨((b : ℝ) : ℂ) • ∑ i, a i • q i, ?_, ?_⟩
    · rw [h3, map_smul, map_smul, map_sum, sup, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, hq])
    · have h5 := enN_sum_le T (N ħ) hε Finset.univ fun i => a i • q i
      simp only [enN_smul] at h5
      have h6 := enN_nonneg T (N ħ) hε (∑ i, a i • q i)
      rw [enN_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hr := hrate ħ hħ (N ħ) τ
      have h7 : enN T (N ħ) (eps (gRen (fun _ _ => 1) ħ) (N ħ) τ) (∑ i, a i • q i) * b ^ 2 ≤ 4 * (2 ^ (Finset.univ : Finset ι).card * ∑ i, ‖a i‖ ^ 2 * enN T (N ħ) (eps (gRen (fun _ _ => 1) ħ) (N ħ) τ) (q i)) := by nlinarith
      calc _ = (ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (N ħ) τ) * (enN T (N ħ) (eps (gRen (fun _ _ => 1) ħ) (N ħ) τ) (∑ i, a i • q i) * b ^ 2) := by ring
        _ ≤ (ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (N ħ) τ) * (4 * (2 ^ (Finset.univ : Finset ι).card * ∑ i, ‖a i‖ ^ 2 * enN T (N ħ) (eps (gRen (fun _ _ => 1) ħ) (N ħ) τ) (q i))) := mul_le_mul_of_nonneg_left h7 hr
        _ = 4 * (2 ^ (Finset.univ : Finset ι).card * ∑ i, ‖a i‖ ^ 2 * (ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) (N ħ) τ * enN T (N ħ) (eps (gRen (fun _ _ => 1) ħ) (N ħ) τ) (q i))) := by
          simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ _ := by gcongr with i _; exact hle i
  · have h2 := sum_limit a fun i j => (element hx ha i j).2 τ hτ v h
    have e : ∀ ħ, ∑ i, ∑ j, conj (a i) * (a j * ⟪x i ħ, WW T L f V N ħ τ v h (x j ħ)⟫_ℂ) = ⟪sup a x ħ, WW T L f V N ħ τ v h (sup a x ħ)⟫_ℂ := fun ħ => by
      rw [sup, map_sum, sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [inner_sum]; exact Finset.sum_congr rfl fun j _ => by rw [map_smul, inner_smul_left, inner_smul_right]
    simp only [e] at h2
    have h3 := (((Complex.continuous_ofReal.tendsto _).comp ((hn.inv₀ one_ne_zero).pow 2))).mul h2
    simp only [inv_one, one_pow, Complex.ofReal_one, one_mul] at h3
    refine h3.congr' ?_
    filter_upwards [hu] with ħ h4
    rw [h4, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    simp only [Function.comp_apply]; push_cast; ring

/-- **A superposition of two different universes follows no single one.** -/
theorem not_one_universe [Nonempty ι] (hx : ∀ i, Follows T L f V N (x i) (P i) (P' i) τ₀ τ₁) (ha : ∀ i j, i ≠ j → SeenApart L f τ₀ τ₁ (P i) (P' i) (P j) (P' j)) {a : ι → ℂ} (h1 : ∑ i, ‖a i‖ ^ 2 = 1)
    {i j : ι} (hij : i ≠ j) (hi : a i ≠ 0) (hj : a j ≠ 0) (Q Q' : Coord 2 → ℝ) : ¬ Follows T L f V N (unitSup a x) Q Q' τ₀ τ₁ := by
  classical
  intro hQ
  have hn := norm_sup hx ha h1
  have hne : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), 1 / 2 < ‖sup a x ħ‖ := hn.eventually (lt_mem_nhds (by norm_num))
  have hu : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), unitSup a x ħ = ((‖sup a x ħ‖⁻¹ : ℝ) : ℂ) • sup a x ħ := hne.mono fun ħ h => if_neg fun h0 => by rw [h0, norm_zero] at h; linarith
  have key : ∀ k, Tendsto (fun ħ => ⟪x k ħ, unitSup a x ħ⟫_ℂ) (𝓝[>] 0) (𝓝 (a k)) := fun k => by
    have h2 := tendsto_finsetSum (Finset.univ : Finset ι) fun j _ => ((element hx ha k j).1).const_mul (a j)
    have h3 := ((Complex.continuous_ofReal.tendsto _).comp (hn.inv₀ one_ne_zero)).mul h2
    simp only [inv_one, Complex.ofReal_one, one_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h3
    refine h3.congr' ?_
    filter_upwards [hu] with ħ h4
    have e : ⟪x k ħ, sup a x ħ⟫_ℂ = ∑ c, a c * ⟪x k ħ, x c ħ⟫_ℂ := by rw [sup, inner_sum]; simp only [inner_smul_right]
    rw [h4, inner_smul_right, e]; rfl
  have same : ∀ k, a k ≠ 0 → ¬ SeenApart L f τ₀ τ₁ (P k) (P' k) Q Q' := fun k hk h => hk (tendsto_nhds_unique (key k) (orthogonal (hx k) hQ h))
  obtain ⟨τ, hτ, v, h, e⟩ := ha i j hij
  have e1 : phase L f τ v h (P i) (P' i) = phase L f τ v h Q Q' := by by_contra hc; exact same i hi ⟨τ, hτ, v, h, hc⟩
  have e2 : phase L f τ v h (P j) (P' j) = phase L f τ v h Q Q' := by by_contra hc; exact same j hj ⟨τ, hτ, v, h, hc⟩
  exact e (e1.trans e2.symm)

end

/-! ## 6. On the lattices of Root II -/

/-- **Every finite probability on universes is followed by a pure state.** On the lattices of `rootIIJoint`, with their number of points: take finitely many Gowdy metrics that solve Einstein's vacuum equations and lie in the table, every two of them somewhere, at some time, at different points of the table, and weights
`w_i ≥ 0` with sum `1`. There are unit states of bounded energy, one for each `ħ`, whose fields have in the limit the mean over the metrics with the weights `w_i`. No hypothesis. -/
theorem rootII_mix (T : WaveSystem ℕ) {L : ℝ} (hL : 0 < L) : ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (N : ℝ → ℕ),
    Separating f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) ∧ (∃ α : ℝ, 0 < α ∧ ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ħ ^ (-α) ≤ N ħ) ∧
    ∀ (ι : Type) [Fintype ι] (P P' lam : ι → Coord 2 → ℝ) (T0 τ₀ τ₁ : ℝ), T0 < τ₀ →
      (∀ i, (∀ r ∈ Gowdy.late T0, ContDiffAt ℝ 3 (P i) r) ∧ (∀ r ∈ Gowdy.late T0, ContDiffAt ℝ 3 (P' i) r) ∧ (∀ r ∈ Gowdy.late T0, ContDiffAt ℝ 2 (lam i) r) ∧
        (∀ t x, T0 < t → P i (Gowdy.pt t (x + L)) = P i (Gowdy.pt t x)) ∧ (∀ t x, T0 < t → P' i (Gowdy.pt t (x + L)) = P' i (Gowdy.pt t x)) ∧ (∀ t x, T0 < t → lam i (Gowdy.pt t (x + L)) = lam i (Gowdy.pt t x)) ∧
        IsVacuum (Gowdy.gowdy (P i) (P' i) (lam i)) (Gowdy.base ⁻¹' Gowdy.late T0) ∧ InTable (P i) (P' i) τ₀ τ₁) →
      (∀ i j, i ≠ j → ∃ τ ∈ Icc τ₀ τ₁, ∃ (θ : ℝ) (g k : W), g • gowdyPt (P i) (P' i) (Gowdy.pt τ θ) ∈ tile ∧ k • gowdyPt (P j) (P' j) (Gowdy.pt τ θ) ∈ tile ∧
        g • gowdyPt (P i) (P' i) (Gowdy.pt τ θ) ≠ k • gowdyPt (P j) (P' j) (Gowdy.pt τ θ)) →
      ∀ w : ι → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 → ∃ x, FollowsMix T L f V N x w P P' τ₀ τ₁ := by
  obtain ⟨f, V, N, hf, hV, hN, hE⟩ := rootIIJoint_rate T hL
  refine ⟨f, V, N, hf, hV, hN, fun ι _ P P' lam T0 τ₀ τ₁ h0 hm hd w hw h1 => ?_⟩
  have hne : Nonempty ι := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    rw [Finset.univ_eq_empty, Finset.sum_empty] at h1
    exact zero_ne_one h1
  choose x hx using fun i => hE (P i) (P' i) (lam i) T0 τ₀ τ₁ (hm i).1 (hm i).2.1 (hm i).2.2.1 (hm i).2.2.2.1 (hm i).2.2.2.2.1 (hm i).2.2.2.2.2.1 (hm i).2.2.2.2.2.2.1 h0 (hm i).2.2.2.2.2.2.2
  have hc : ∀ i, ∀ τ, T0 < τ → Continuous fun θ => gowdyPt (P i) (P' i) (Gowdy.pt τ θ) := fun i τ hτ => by
    have hpt : Continuous fun θ : ℝ => Gowdy.pt τ θ := continuous_pi fun m => by fin_cases m <;> simp [Gowdy.pt] <;> fun_prop
    have c1 : Continuous fun θ => P i (Gowdy.pt τ θ) := continuous_iff_continuousAt.2 fun θ => ContinuousAt.comp (f := fun θ => Gowdy.pt τ θ) ((hm i).1 _ (show T0 < Gowdy.pt τ θ 0 from hτ)).continuousAt hpt.continuousAt
    have c2 : Continuous fun θ => P' i (Gowdy.pt τ θ) := continuous_iff_continuousAt.2 fun θ => ContinuousAt.comp (f := fun θ => Gowdy.pt τ θ) ((hm i).2.1 _ (show T0 < Gowdy.pt τ θ 0 from hτ)).continuousAt hpt.continuousAt
    refine UpperHalfPlane.isEmbedding_coe.continuous_iff.2 ?_
    have e : ((↑) : ℍ → ℂ) ∘ (fun θ => gowdyPt (P i) (P' i) (Gowdy.pt τ θ)) = fun θ => ((P' i (Gowdy.pt τ θ) : ℝ) : ℂ) + ((Real.exp (-P i (Gowdy.pt τ θ)) : ℝ) : ℂ) * Complex.I := funext fun θ => Complex.mk_eq_add_mul_I _ _
    rw [e]
    exact (Complex.continuous_ofReal.comp c2).add ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp c1.neg)).mul continuous_const)
  have hper : ∀ i, ∀ τ, T0 < τ → ∀ θ, gowdyPt (P i) (P' i) (Gowdy.pt τ (θ + L)) = gowdyPt (P i) (P' i) (Gowdy.pt τ θ) := fun i τ hτ θ => by
    apply UpperHalfPlane.ext; apply Complex.ext
    · show P' i _ = P' i _; exact (hm i).2.2.2.2.1 τ θ hτ
    · show Real.exp (-P i _) = Real.exp (-P i _); rw [(hm i).2.2.2.1 τ θ hτ]
  have ha : ∀ i j, i ≠ j → SeenApart L f τ₀ τ₁ (P i) (P' i) (P j) (P' j) := fun i j hij => by
    obtain ⟨τ, hτ, θ, g, k, h2, h3, h4⟩ := hd i j hij
    have hτ0 : T0 < τ := h0.trans_le hτ.1
    exact apart_of_ne hL hf hτ (hc i τ hτ0) (hc j τ hτ0) (hper i τ hτ0) (hper j τ hτ0) h2 h3 h4
  have hsq : ∀ i, ‖((√(w i) : ℝ) : ℂ)‖ ^ 2 = w i := fun i => by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hw i)]
  have h2 := superposition (a := fun i => ((√(w i) : ℝ) : ℂ)) (rate_sign hL) hx ha (by simp only [hsq]; exact h1)
  simp only [hsq] at h2
  exact ⟨_, h2⟩

end RH.UniverseMix

end

#print axioms RH.UniverseMix.orthogonal
#print axioms RH.UniverseMix.apart_of_ne
#print axioms RH.UniverseMix.superposition
#print axioms RH.UniverseMix.not_one_universe
#print axioms RH.UniverseMix.rootII_mix
