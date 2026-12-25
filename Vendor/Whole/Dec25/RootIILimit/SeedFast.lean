import Vendor.Whole.Dec25.RootIILimit.SeedEvolve
import Vendor.Whole.Dec25.RootIILimit.TimesSmooth

/-!
# A renormalisation for which every field of `CoreInputs'` but `signal` is a theorem, and `signal` is false

For the Gowdy couplings with `(n + 1)³/(ħ Z ħ n) → 0` (`FastZ`), insertions with a slope and a bound uniform in `n`, any `T : WaveSystem κ`, `ħ, L > 0`, any lattice evolutions `V`, and the
phases `seedPhase` (the phase of the overlap of the lowest state of the time `σ`, carried to `0`, with that of the time `0`):

* **`seeds_const`**: the seeds of all times tend to that of the time `0`, uniformly on bounded intervals. So **`fast_seeds`** : `UniformSeeds`, **`fast_folium`** : `OneFolium`.
* `act_near`: a product of insertions multiplies the seeds by a number that does not see the times. So **`fast_equalTime`** : `EqualTimeCyclic`; and `fast_times`, `fast_slice`, `fast_causal`,
  `fast_arcs`, `fast_billiards`.
* **`fast_not_signal`**: `LatticeSignal` fails. `fast_no_core`: so `CoreInputs'` fails, for every choice of the phases.
* **`fast_explicit`**: `Z ħ n = 1 + ħ (n + 1)⁴`, `A = smoothObs` (observables that distinguish the points of the table): `Renormalised'` holds, `Renormalised` does not, and
  the three inputs of the evolution clause hold.

**What this says.** The three inputs of the evolution clause can be met by the Gowdy lattices, but here for a poor reason: the points decouple as `n → ∞` and every smeared field
becomes a number, so the space of the limit is one line. No theorem here removes a field from `GowdyCore'`: by `gap_closes` the three have to be proved for a `Z` where the gap closes like
`1/n`, and these `Z` are not of that kind.

Used by name: `evolve_ground`, `ground_near`, `overlap_phase`, `overlap_ge` (`SeedEvolve.lean`), `insertion_near_line`, `gap_zero` (`SeedGap.lean`), `act_sub`, `uniformTests_of_bounded`
(`Words.lean`), `uniformDecoupling_of_states` (`Decouple.lean`), `smoothObs_slope`, `smoothObs_separating` (`TimesSmooth.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-! ## 1. The phases, and the number a product of insertions becomes -/

/-- The phase that brings the lowest state of the time `σ`, carried to the time `0`, back to that of the time `0`. -/
def seedPhase (g : ℕ → ℝ → ℝ) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (n : ℕ) (σ : ℝ) : ℝ :=
  -Complex.arg ⟪vac T (n + 1) (eps_nonneg g n 0), V n 0 σ (vac T (n + 1) (eps_nonneg g n σ))⟫_ℂ

theorem seedPhase_zero {g : ℕ → ℝ → ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : Laws V) (n : ℕ) : seedPhase T g V n 0 = 0 := by
  rw [seedPhase, hV.1]
  show -Complex.arg ⟪vac T (n + 1) (eps_nonneg g n 0), vac T (n + 1) (eps_nonneg g n 0)⟫_ℂ = 0
  rw [inner_self_eq_norm_sq_to_K, norm_vac]
  simp

/-- The mean of the exponential of a smeared field in the lowest state of the uncoupled points. -/
def chi (B : ℕ → ℕ → Obs) (n : ℕ) (a : ℕ × Test L) : ℂ := ⟪v₀ T n, phaseU (smear L B n a.1 a.2) (v₀ T n)⟫_ℂ

/-- The product of these means. It does not see the times of the insertions. -/
def chiW (B : ℕ → ℕ → Obs) (n : ℕ) (u : List (ℕ × Test L)) : ℂ := (u.map (chi T B n)).prod

theorem norm_chi_le (B : ℕ → ℕ → Obs) (n : ℕ) (a : ℕ × Test L) : ‖chi T B n a‖ ≤ 1 :=
  (norm_inner_le_norm _ _).trans (by rw [LinearIsometryEquiv.norm_map, norm_v₀, one_mul])

theorem norm_chiW_le (B : ℕ → ℕ → Obs) (n : ℕ) (u : List (ℕ × Test L)) : ‖chiW T B n u‖ ≤ 1 := by
  induction u with
  | nil => simp [chiW]
  | cons a u ih =>
    have e : chiW T B n (a :: u) = chi T B n a * chiW T B n u := by simp [chiW]
    rw [e, norm_mul]
    exact mul_le_one₀ (norm_chi_le T B n a) (norm_nonneg _) ih

/-- A product of insertions without the times. -/
def noTimes (w : List (Insertion L)) : List (ℕ × Test L) := w.map Prod.snd

theorem noTimes_atTime (τ : ℝ) (u : List (ℕ × Test L)) : noTimes (atTime τ u) = u := by
  rw [noTimes, atTime, List.map_map]
  exact List.map_id u

theorem act_smul (n : ℕ) (A : ℝ → ℕ → ℕ → Obs) (V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (c : ℂ) (x : HN (n + 1)) (w : List (Insertion L)) :
    act n A V (c • x) w = c • act n A V x w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [act, ih, map_smul]; rfl

/-- The renormalisations of this file: `Z` grows faster than `n³`. -/
def FastZ (Z : ℝ → ℕ → ℝ) (ħ : ℝ) : Prop := Tendsto (xN Z ħ) atTop (𝓝 0)

/-! ## 2. The estimates in the limit -/

section fast

variable {T} {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {B : ℕ → ℕ → Obs}
  {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) (hx : FastZ Z ħ)
include hħ hZ hL hV hx

/-- The evolution fixes the lowest state of the uncoupled points in the limit, uniformly on bounded intervals of times. -/
theorem evolve_small (R : ℝ) (hR : 0 ≤ R) : ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ n, ∀ τ ∈ Icc (-R) R, ∀ σ ∈ Icc (-R) R, ‖V n τ σ (v₀ T n) - v₀ T n‖ ≤ d n := by
  obtain ⟨K, hK, h⟩ := evolve_ground T
  refine ⟨fun n => √(K * (Real.exp (2 * R) * R / L) * xN Z ħ n), ?_, fun n τ hτ σ hσ => Real.le_sqrt_of_sq_le (h n (mul_pos hħ (hZ n)) hL (hV n) R hR τ hτ σ hσ)⟩
  have := (Tendsto.const_mul (K * (Real.exp (2 * R) * R / L)) hx).sqrt
  rwa [mul_zero, Real.sqrt_zero] at this

omit hL hV in
theorem ground_small (R : ℝ) : ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ n, ∀ τ ∈ Icc (-R) R,
    ‖vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ) - ⟪v₀ T n, vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ)⟫_ℂ • v₀ T n‖ ≤ d n := by
  obtain ⟨K, hK, h⟩ := ground_near T
  refine ⟨fun n => √(K * Real.exp (2 * R) * xN Z ħ n ^ 2), ?_, fun n τ hτ => Real.le_sqrt_of_sq_le (h n (mul_pos hħ (hZ n)) R τ hτ)⟩
  have := (Tendsto.const_mul (K * Real.exp (2 * R)) (hx.pow 2)).sqrt
  rwa [zero_pow two_ne_zero, mul_zero, Real.sqrt_zero] at this

omit hx in
theorem norm_seed (θ : ℕ → ℝ → ℝ) (n : ℕ) (σ : ℝ) : ‖seed T (gRen Z ħ) V θ n σ‖ = 1 := by rw [seed, LinearIsometryEquiv.norm_map, norm_latRef]

/-- **The seeds of all times tend to that of the time `0`**, uniformly on bounded intervals. -/
theorem seeds_const (R : ℝ) (hR : 0 ≤ R) : ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ n, ∀ σ ∈ Icc (-R) R,
    ‖seed T (gRen Z ħ) V (seedPhase T (gRen Z ħ) V) n 0 - seed T (gRen Z ħ) V (seedPhase T (gRen Z ħ) V) n σ‖ ≤ d n := by
  obtain ⟨d₁, h1, h1'⟩ := evolve_small hħ hZ hL hV hx R hR
  obtain ⟨d₂, h2, h2'⟩ := ground_small (T := T) hħ hZ hx R
  have m0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
  refine ⟨fun n => √(4 * d₂ n + 4 * (d₂ n + d₁ n)), ?_, fun n σ hσ => ?_⟩
  · have := ((h2.const_mul 4).add ((h2.add h1).const_mul 4)).sqrt
    simpa using this
  rw [seed_zero (laws_of_flow hV) (seedPhase_zero T (laws_of_flow hV))]
  set a := vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0) with ha
  set y := vac T (n + 1) (eps_nonneg (gRen Z ħ) n σ) with hy
  set b := V n 0 σ y with hb
  have na : ‖a‖ = 1 := norm_vac _ _ _
  have ny : ‖y‖ = 1 := norm_vac _ _ _
  have nb : ‖b‖ = 1 := by rw [hb, LinearIsometryEquiv.norm_map, ny]
  have e : seed T (gRen Z ħ) V (seedPhase T (gRen Z ħ) V) n σ = Complex.exp (((-Complex.arg ⟪a, b⟫_ℂ : ℝ) : ℂ) * Complex.I) • b := by
    rw [seed, latRef, map_smul]; rfl
  have pr : ∀ z : HN (n + 1), ‖z‖ = 1 → ‖⟪v₀ T n, z⟫_ℂ‖ ≤ 1 := fun z hz => (norm_inner_le_norm _ _).trans (by rw [norm_v₀, hz, one_mul])
  have hb2 : ‖b - ⟪v₀ T n, y⟫_ℂ • v₀ T n‖ ≤ d₂ n + d₁ n := by
    have e1 : b - ⟪v₀ T n, y⟫_ℂ • v₀ T n = V n 0 σ (y - ⟪v₀ T n, y⟫_ℂ • v₀ T n) + ⟪v₀ T n, y⟫_ℂ • (V n 0 σ (v₀ T n) - v₀ T n) := by
      rw [map_sub, map_smul, smul_sub, hb]; abel
    rw [e1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [LinearIsometryEquiv.norm_map]; exact h2' n σ hσ
    · rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) (pr y ny)).trans (h1' n 0 m0 σ hσ)
  have ov := overlap_ge nb (norm_v₀ T n) na (pr a na) (pr y ny) (h2' n 0 m0) hb2
  refine Real.le_sqrt_of_sq_le ?_
  rw [e, overlap_phase na nb]
  linarith

/-- **`UniformSeeds` for the Gowdy lattices with a fast renormalisation.** -/
theorem fast_seeds : UniformSeeds (seed T (gRen Z ħ) V (seedPhase T (gRen Z ħ) V)) := fun σ η hη => by
  obtain ⟨d, h1, h2⟩ := seeds_const hħ hZ hL hV hx (|σ| + 1) (by positivity)
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [h1.eventually_le_const (half_pos hη)] with n hn σ' hσ
  have m1 : σ ∈ Icc (-(|σ| + 1)) (|σ| + 1) := abs_le.1 (by linarith)
  have m2 : σ' ∈ Icc (-(|σ| + 1)) (|σ| + 1) := abs_le.1 (by
    have := abs_sub_abs_le_abs_sub σ' σ
    linarith)
  have k1 := h2 n σ m1
  have k2 := h2 n σ' m2
  rw [norm_sub_rev] at k1
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)

/-- **`OneFolium` for the Gowdy lattices with a fast renormalisation**: the combination is the empty product. -/
theorem fast_folium (A : ℝ → ℕ → ℕ → Obs) : OneFolium L A V (seed T (gRen Z ħ) V (seedPhase T (gRen Z ħ) V)) := fun σ η hη => by
  obtain ⟨d, h1, h2⟩ := seeds_const hħ hZ hL hV hx |σ| (abs_nonneg _)
  refine ⟨Finsupp.single [] 1, ?_⟩
  filter_upwards [h1.eventually_le_const hη] with n hn
  rw [Finsupp.sum_single_index (by rw [zero_smul]), one_smul]
  exact (h2 n σ (abs_le.1 le_rfl)).trans hn

variable (hB : ∀ v, ∃ C, ∀ n, Slope C (B n v))
include hB

/-- One insertion multiplies the lowest state of the uncoupled points by its mean, uniformly on bounded intervals of times. -/
theorem insertion_small (R : ℝ) (hR : 0 ≤ R) (a : ℕ × Test L) : ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ n, ∀ τ ∈ Icc (-R) R,
    ‖latU n (fun _ => B) (V n) (τ, a) (v₀ T n) - chi T B n a • v₀ T n‖ ≤ d n := by
  obtain ⟨d, h1, h2⟩ := evolve_small hħ hZ hL hV hx R hR
  obtain ⟨γ, hγ, hg⟩ := gap_zero T
  obtain ⟨C, hC⟩ := hB a.1
  obtain ⟨b, -, hb⟩ := test_bound hL a.2
  have m0 : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR⟩
  refine ⟨fun n => d n + √(4 * C ^ 2 * (L ^ 2 * b ^ 2) / (((n : ℝ) + 1) * γ)) + d n, ?_, fun n τ hτ => ?_⟩
  · have k1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * γ) atTop atTop := (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hγ
    have k2 := ((tendsto_const_nhds (x := 4 * C ^ 2 * (L ^ 2 * b ^ 2))).div_atTop k1).sqrt
    rw [Real.sqrt_zero] at k2
    simpa using (h1.add k2).add h1
  set P := phaseU (smear L B n a.1 a.2)
  set v := v₀ T n with hv
  have hI : ‖P v - chi T B n a • v‖ ≤ √(4 * C ^ 2 * (L ^ 2 * b ^ 2) / (((n : ℝ) + 1) * γ)) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hp : 0 < ((n : ℝ) + 1) * γ := by positivity
    rw [le_div_iff₀ hp, mul_comm]
    have k1 := insertion_near_line T n (hC n) a.2 hb le_rfl
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) k1
    exact mul_le_mul_of_nonneg_left (hg n).1 (by positivity)
  have e : latU n (fun _ => B) (V n) (τ, a) v - chi T B n a • v =
      V n 0 τ (P (V n τ 0 v - v)) + V n 0 τ (P v - chi T B n a • v) + chi T B n a • (V n 0 τ v - v) := by
    show V n 0 τ (P (V n τ 0 v)) - _ = _
    rw [map_sub, map_sub, map_sub, map_smul, smul_sub]
    abel
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; exact h2 n τ hτ 0 m0
  · rw [LinearIsometryEquiv.norm_map]; exact hI
  · rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_chi_le T B n a)).trans (h2 n 0 m0 τ hτ)

/-- A product of insertions multiplies the lowest state of the uncoupled points by a number that does not see the times. -/
theorem word_small (w : List (Insertion L)) : ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ n,
    ‖act n (fun _ => B) (V n) (v₀ T n) w - chiW T B n (noTimes w) • v₀ T n‖ ≤ d n := by
  induction w with
  | nil => exact ⟨fun _ => 0, tendsto_const_nhds, fun n => by simp [act, chiW, noTimes]⟩
  | cons a w ih =>
    obtain ⟨d, h1, h2⟩ := ih
    obtain ⟨d', h3, h4⟩ := insertion_small hħ hZ hL hV hx hB |a.1| (abs_nonneg _) a.2
    refine ⟨fun n => d n + d' n, by simpa using h1.add h3, fun n => ?_⟩
    have e0 : chiW T B n (noTimes (a :: w)) = chi T B n a.2 * chiW T B n (noTimes w) := by simp [chiW, noTimes]
    have e : act n (fun _ => B) (V n) (v₀ T n) (a :: w) - chiW T B n (noTimes (a :: w)) • v₀ T n =
        latU n (fun _ => B) (V n) a (act n (fun _ => B) (V n) (v₀ T n) w - chiW T B n (noTimes w) • v₀ T n) +
          chiW T B n (noTimes w) • (latU n (fun _ => B) (V n) a (v₀ T n) - chi T B n a.2 • v₀ T n) := by
      rw [act, map_sub, map_smul, smul_sub, smul_smul, e0, mul_comm (chi T B n a.2)]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [LinearIsometryEquiv.norm_map]; exact h2 n
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_chiW_le T B n _)).trans (h4 n a.1 (abs_le.1 le_rfl))

/-- **Every product of insertions on every seed tends to one line, and the number does not see the times**: neither those of the insertions nor that of the seed. -/
theorem act_near (σ : ℝ) (w : List (Insertion L)) : ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 0) ∧ ∀ n,
    ‖act n (fun _ => B) (V n) (seed T (gRen Z ħ) V (seedPhase T (gRen Z ħ) V) n σ) w -
      (chiW T B n (noTimes w) * ⟪v₀ T n, vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0)⟫_ℂ) • v₀ T n‖ ≤ d n := by
  obtain ⟨d₁, h1, h1'⟩ := seeds_const hħ hZ hL hV hx |σ| (abs_nonneg _)
  obtain ⟨d₂, h2, h2'⟩ := ground_small (T := T) hħ hZ hx 0
  obtain ⟨d₃, h3, h3'⟩ := word_small hħ hZ hL hV hx hB w
  refine ⟨fun n => d₁ n + d₂ n + d₃ n, by simpa using (h1.add h2).add h3, fun n => ?_⟩
  set s := seed T (gRen Z ħ) V (seedPhase T (gRen Z ħ) V) n σ
  set a := vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0) with ha
  set α := ⟪v₀ T n, a⟫_ℂ with hα
  have hα1 : ‖α‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by rw [norm_v₀, ha, norm_vac, one_mul])
  have k1 : ‖s - a‖ ≤ d₁ n := by
    have := h1' n σ (abs_le.1 le_rfl)
    rwa [seed_zero (laws_of_flow hV) (seedPhase_zero T (laws_of_flow hV)), norm_sub_rev] at this
  have k2 : ‖a - α • v₀ T n‖ ≤ d₂ n := h2' n 0 (by simp)
  have k3 : ‖s - α • v₀ T n‖ ≤ d₁ n + d₂ n := (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add k1 k2)
  have k4 : ‖act n (fun _ => B) (V n) (α • v₀ T n) w - (chiW T B n (noTimes w) * α) • v₀ T n‖ ≤ d₃ n := by
    rw [act_smul, mul_comm, ← smul_smul, ← smul_sub, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hα1).trans (h3' n)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (act n (fun _ => B) (V n) (α • v₀ T n) w) _).trans (add_le_add ?_ k4)
  rw [act_sub]
  exact k3

/-- Two products with the same insertions at other times, on two seeds, tend to each other. -/
theorem act_same (σ σ' : ℝ) {w w' : List (Insertion L)} (h : ∀ n, chiW T B n (noTimes w) = chiW T B n (noTimes w')) :
    Tendsto (fun n => ‖act n (fun _ => B) (V n) (seed T (gRen Z ħ) V (seedPhase T (gRen Z ħ) V) n σ) w -
      act n (fun _ => B) (V n) (seed T (gRen Z ħ) V (seedPhase T (gRen Z ħ) V) n σ') w'‖) atTop (𝓝 0) := by
  obtain ⟨d, h1, h2⟩ := act_near hħ hZ hL hV hx hB σ w
  obtain ⟨d', h3, h4⟩ := act_near hħ hZ hL hV hx hB σ' w'
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (show Tendsto (fun n => d n + d' n) atTop (𝓝 0) by simpa using h1.add h3)
  have k1 := h2 n
  have k2 := h4 n
  rw [h n] at k1
  rw [norm_sub_rev] at k2
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add k1 k2)

/-! ## 3. The fields of `CoreInputs'` -/

/-- **`EqualTimeCyclic` for the Gowdy lattices with a fast renormalisation**: the combination is the same product with all the times moved to `τ`. -/
theorem fast_equalTime : EqualTimeCyclic L (fun _ => B) V (seed T (gRen Z ħ) V (seedPhase T (gRen Z ħ) V)) := fun τ w η hη => by
  refine ⟨Finsupp.single (noTimes w) 1, ?_⟩
  filter_upwards [(act_same hħ hZ hL hV hx hB τ 0 (w := atTime τ (noTimes w)) (w' := w) fun n => by rw [noTimes_atTime]).eventually_le_const hη] with n hn
  rw [Finsupp.sum_single_index (by rw [zero_smul]), one_smul]
  exact hn

theorem fast_times : UniformTimes L (fun _ => B) V (seed T (gRen Z ħ) V (seedPhase T (gRen Z ħ) V)) := fun σ w v h τ η hη => by
  obtain ⟨d, h1, h2⟩ := act_near hħ hZ hL hV hx hB σ w
  obtain ⟨d', h3, h4⟩ := insertion_small hħ hZ hL hV hx hB (|τ| + 1) (by positivity) (v, h)
  refine ⟨1, one_pos, ?_⟩
  have lim : Tendsto (fun n => (d n + d' n) + (d n + d' n)) atTop (𝓝 0) := by simpa using (h1.add h3).add (h1.add h3)
  filter_upwards [lim.eventually_le_const hη] with n hn τ' hτ'
  set y := act n (fun _ => B) (V n) (seed T (gRen Z ħ) V (seedPhase T (gRen Z ħ) V) n σ) w
  set β := chiW T B n (noTimes w) * ⟪v₀ T n, vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0)⟫_ℂ with hβ
  have hβ1 : ‖β‖ ≤ 1 := by
    rw [hβ, norm_mul]
    exact mul_le_one₀ (norm_chiW_le T B n _) (norm_nonneg _) ((norm_inner_le_norm _ _).trans (by rw [norm_v₀, norm_vac, one_mul]))
  have key : ∀ t, |t| ≤ |τ| + 1 → ‖latU n (fun _ => B) (V n) (t, v, h) y - β • chi T B n (v, h) • v₀ T n‖ ≤ d n + d' n := fun t ht => by
    have e : latU n (fun _ => B) (V n) (t, v, h) y - β • chi T B n (v, h) • v₀ T n = latU n (fun _ => B) (V n) (t, v, h) (y - β • v₀ T n) +
        β • (latU n (fun _ => B) (V n) (t, v, h) (v₀ T n) - chi T B n (v, h) • v₀ T n) := by rw [map_sub, map_smul, smul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [LinearIsometryEquiv.norm_map]; exact h2 n
    · rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) hβ1).trans (h4 n t (abs_le.1 ht))
  have k1 := key τ' (by have := abs_sub_abs_le_abs_sub τ' τ; linarith)
  have k2 := key τ (by linarith)
  rw [norm_sub_rev] at k2
  exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add k1 k2)).trans hn

omit hħ hZ hL hx hB in
/-- The state of lowest energy at the time `0` is the seed of the time `0`. -/
theorem vac0_eq (n : ℕ) : vac0 T (gRen Z ħ) n () = seed T (gRen Z ħ) V (seedPhase T (gRen Z ħ) V) n 0 :=
  (seed_zero (laws_of_flow hV) (seedPhase_zero T (laws_of_flow hV)) n).symm

theorem fast_slice : LatticeSlice L (fun _ => B) V fun n => vac0 T (gRen Z ħ) n () := fun σ δ hδ w η hη => by
  refine ⟨Finsupp.single (atTime σ (noTimes w)) 1, fun m hm a ha => ?_, ?_⟩
  · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    show |σ - σ| < δ
    rwa [sub_self, abs_zero]
  · filter_upwards [(act_same hħ hZ hL hV hx hB 0 0 (w := atTime σ (noTimes w)) (w' := w) fun n => by rw [noTimes_atTime]).eventually_le_const hη] with n hn
    rw [Finsupp.sum_single_index (by rw [zero_smul]), one_smul, vac0_eq hV]
    exact hn

/-- All commutators tend to `0`, whatever the supports. -/
theorem fast_commutator (a b : Insertion L) (w w' : List (Insertion L)) : Tendsto (fun n => ⟪act n (fun _ => B) (V n) (vac0 T (gRen Z ħ) n ()) w,
    act n (fun _ => B) (V n) (vac0 T (gRen Z ħ) n ()) (a :: b :: w') - act n (fun _ => B) (V n) (vac0 T (gRen Z ħ) n ()) (b :: a :: w')⟫_ℂ) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) (act_same hħ hZ hL hV hx hB 0 0 (w := a :: b :: w') (w' := b :: a :: w') fun n => by
    simp only [chiW, noTimes, List.map_cons, List.prod_cons]; ring)
  rw [vac0_eq hV]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [norm_act, norm_seed hħ hZ hL hV, one_mul]

theorem fast_causal : LatticeCausal L (fun _ => B) V fun n => vac0 T (gRen Z ħ) n () := fun v u h k τ σ _ w w' =>
  fast_commutator hħ hZ hL hV hx hB (τ, v, h) (σ, u, k) w w'

/-- **`LatticeSignal` fails.** -/
theorem fast_not_signal : ¬ LatticeSignal L (fun _ => B) V fun n => vac0 T (gRen Z ħ) n () := fun H => by
  obtain ⟨v, u, h, k, τ, σ, -, w, w', γ, hγ, h1⟩ := H (1 / 2) (by norm_num) (by norm_num)
  have h2 := (fast_commutator hħ hZ hL hV hx hB (τ, v, h) (σ, u, k) w w').norm
  rw [norm_zero] at h2
  exact absurd (ge_of_tendsto h2 h1) (not_le.2 hγ)

theorem fast_arcs : LatticeLocal L (fun _ => B) V fun n => vac0 T (gRen Z ħ) n () := fun d hd => by
  refine ⟨0, fun τ σ _ _ v h δ hδ w w' η hη => ⟨Finsupp.single [(σ, v, h)] 1, fun m hm a ha => ?_, ?_, ?_⟩⟩
  · obtain rfl := Finset.mem_singleton.1 (Finsupp.support_single_subset hm)
    obtain rfl := List.mem_singleton.1 ha
    refine ⟨by show |σ - σ| < δ; rwa [sub_self, abs_zero], fun y hy => ⟨y, hy, ?_⟩⟩
    rw [circDist, sub_self, AddCircle.coe_zero, norm_zero]
    exact hd.le
  · filter_upwards [(act_same hħ hZ hL hV hx hB 0 0 (w := (σ, v, h) :: w) (w' := (τ, v, h) :: w) fun n => rfl).eventually_le_const hη] with n hn
    rw [Finsupp.sum_single_index (by rw [zero_smul]), one_smul, vac0_eq hV]
    exact hn
  · filter_upwards [(act_same hħ hZ hL hV hx hB 0 0 (w := (σ, v, -h) :: w') (w' := (τ, v, -h) :: w') fun n => rfl).eventually_le_const hη] with n hn
    rw [Finsupp.sum_single_index (by rw [map_zero, zero_smul]), map_one, one_smul, vac0_eq hV]
    exact hn

omit hħ hZ hL hV hx hB in
/-- Independent billiards keep their lowest state. -/
theorem freeFlow_ground (n : ℕ) (ρ s : ℝ) : freeFlow T n ρ s (v₀ T n) = v₀ T n := by
  rw [freeFlow, v₀, vac, Evolution.flow_basis, Evolution.phase]
  simp

theorem fast_billiards (ρ : ℕ → ℝ) : UniformDecoupling T L (gRen Z ħ) (fun _ => B) V ρ :=
  uniformDecoupling_of_states (laws_of_flow hV) fun w η hη => ⟨0, fun τ s _ _ => by
    obtain ⟨d, h1, h2⟩ := act_near hħ hZ hL hV hx hB 0 w
    obtain ⟨d', h3, h4⟩ := evolve_small hħ hZ hL hV hx (|τ| + |s|) (by positivity)
    have lim : Tendsto (fun n => (d n + d' n) + (d n + d' n)) atTop (𝓝 0) := by simpa using (h1.add h3).add (h1.add h3)
    filter_upwards [lim.eventually_le_const hη] with n hn
    have k0 := h2 n
    rw [← vac0_eq hV] at k0
    rw [latState_eq_act]
    set y := act n (fun _ => B) (V n) (vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0)) w with hy
    set β := chiW T B n (noTimes w) * ⟪v₀ T n, vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0)⟫_ℂ with hβ
    have k0 : ‖y - β • v₀ T n‖ ≤ d n := k0
    have hβ1 : ‖β‖ ≤ 1 := by
      rw [hβ, norm_mul]
      exact mul_le_one₀ (norm_chiW_le T B n _) (norm_nonneg _) ((norm_inner_le_norm _ _).trans (by rw [norm_v₀, norm_vac, one_mul]))
    have m0 : (0 : ℝ) ∈ Icc (-(|τ| + |s|)) (|τ| + |s|) := ⟨by linarith [abs_nonneg τ, abs_nonneg s], by positivity⟩
    have key : ∀ t ∈ Icc (-(|τ| + |s|)) (|τ| + |s|), ‖V n t 0 y - β • v₀ T n‖ ≤ d n + d' n := fun t ht => by
      have e : V n t 0 y - β • v₀ T n = V n t 0 (y - β • v₀ T n) + β • (V n t 0 (v₀ T n) - v₀ T n) := by rw [map_sub, map_smul, smul_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [LinearIsometryEquiv.norm_map]; exact k0
      · rw [norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) hβ1).trans (h4 n t ht 0 m0)
    have a1 := key (τ + s) (abs_le.1 (abs_add_le _ _))
    have a2 : ‖β • v₀ T n - freeFlow T n (ρ n) s (V n τ 0 y)‖ ≤ d n + d' n := by
      have e : β • v₀ T n = freeFlow T n (ρ n) s (β • v₀ T n) := by rw [map_smul, freeFlow_ground]
      rw [e, ← map_sub, LinearIsometryEquiv.norm_map, norm_sub_rev]
      exact key τ (abs_le.1 (by linarith [abs_nonneg s]))
    exact ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add a1 a2)).trans hn⟩

/-- `CoreInputs'` fails for every choice of the phases and of the rate of the billiards. -/
theorem fast_no_core (ρ : ℕ → ℝ) (θ : ℕ → ℝ → ℝ) : ¬ CoreInputs' T L (gRen Z ħ) (fun _ => B) V ρ θ := fun I =>
  fast_not_signal hħ hZ hL hV hx hB I.signal

/-- **All the fields of `CoreInputs'` but `signal`, together.** -/
theorem fast_all_but_signal (hb : ∀ v, ∃ C, ∀ n, ‖(B n v).1‖ ≤ C) (ρ : ℕ → ℝ) :
    let ω := seed T (gRen Z ħ) V (seedPhase T (gRen Z ħ) V)
    (∀ n, seedPhase T (gRen Z ħ) V n 0 = 0) ∧ UniformTimes L (fun _ => B) V ω ∧ UniformTests L (fun _ => B) V ω ∧ UniformSeeds ω ∧ OneFolium L (fun _ => B) V ω ∧
      EqualTimeCyclic L (fun _ => B) V ω ∧ LatticeSlice L (fun _ => B) V (fun n => vac0 T (gRen Z ħ) n ()) ∧
      LatticeCausal L (fun _ => B) V (fun n => vac0 T (gRen Z ħ) n ()) ∧ LatticeLocal L (fun _ => B) V (fun n => vac0 T (gRen Z ħ) n ()) ∧
      UniformDecoupling T L (gRen Z ħ) (fun _ => B) V ρ ∧ ¬ LatticeSignal L (fun _ => B) V (fun n => vac0 T (gRen Z ħ) n ()) :=
  ⟨seedPhase_zero T (laws_of_flow hV), fast_times hħ hZ hL hV hx hB,
    uniformTests_of_bounded (laws_of_flow hV) hL (fun n σ => (norm_seed hħ hZ hL hV _ n σ).le) (fun _ => hb), fast_seeds hħ hZ hL hV hx, fast_folium hħ hZ hL hV hx _,
    fast_equalTime hħ hZ hL hV hx hB, fast_slice hħ hZ hL hV hx hB, fast_causal hħ hZ hL hV hx hB, fast_arcs hħ hZ hL hV hx hB, fast_billiards hħ hZ hL hV hx hB ρ,
    fast_not_signal hħ hZ hL hV hx hB⟩

end fast

/-! ## 4. Explicit parameters -/

/-- The renormalisation `1 + ħ (n + 1)⁴`. -/
def Zfast (ħ : ℝ) (n : ℕ) : ℝ := 1 + ħ * ((n : ℝ) + 1) ^ 4

theorem Zfast_pos {ħ : ℝ} (h : 0 < ħ) (n : ℕ) : 0 < Zfast ħ n := by unfold Zfast; positivity

theorem Zfast_fast {ħ : ℝ} (h : 0 < ħ) : FastZ Zfast ħ := by
  have h1 : Tendsto (fun n : ℕ => 1 / ħ ^ 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (1 / ħ ^ 2 * 0)) := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
  rw [mul_zero] at h1
  refine squeeze_zero (fun n => ?_) (fun n => ?_) h1
  · have := Zfast_pos h n
    unfold xN; positivity
  · have hp := Zfast_pos h n
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [xN, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity), Zfast]
    nlinarith

theorem Zfast_renormalised' (f : ℕ → Obs) : Renormalised' Zfast (fun _ _ => f) f where
  Z_pos _ h n := Zfast_pos h n
  Z_classical n := by
    have h : Continuous fun ħ : ℝ => Zfast ħ n := by unfold Zfast; fun_prop
    have h1 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [Zfast] using h1
  A_classical := ⟨fun _ _ _ => 1, fun _ _ _ => 0, fun _ _ => f, fun _ _ _ _ => one_pos, fun _ _ => tendsto_const_nhds, fun _ _ => tendsto_const_nhds,
    fun _ _ _ _ _ => by rw [one_mul, add_zero], fun ε hε => ⟨1, one_pos, fun _ _ _ _ _ _ => by rwa [sub_self, abs_zero]⟩⟩

/-- The old condition on the renormalisation excludes it. -/
theorem Zfast_not_renormalised (A : ℝ → ℕ → ℕ → Obs) (f : ℕ → Obs) : ¬ Renormalised Zfast A f := fun H => by
  obtain ⟨δ, h1, h2⟩ := H.Z_classical 1 one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  have h3 := h2 (δ / 2) (half_pos h1) (half_lt_self h1) n
  rw [Zfast, add_sub_cancel_left, abs_of_pos (by positivity)] at h3
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h4 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 4 := le_self_pow₀ hN (by norm_num)
  rw [div_lt_iff₀ h1] at hn
  nlinarith

/-- **The three inputs of the evolution clause for the Gowdy lattices, with explicit parameters and nothing assumed**, together with the input that fails there. -/
theorem fast_explicit (hL : 0 < L) : Separating smoothObs ∧ Renormalised' Zfast (fun _ _ => smoothObs) smoothObs ∧ ∀ ħ : ℝ, 0 < ħ →
    ∃ V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1), (∀ n, IsLatticeFlow T L (gRen Zfast ħ) (cCl ħ) n (V n)) ∧
      (∀ n, seedPhase T (gRen Zfast ħ) V n 0 = 0) ∧ UniformSeeds (seed T (gRen Zfast ħ) V (seedPhase T (gRen Zfast ħ) V)) ∧
      OneFolium L (fun _ _ => smoothObs) V (seed T (gRen Zfast ħ) V (seedPhase T (gRen Zfast ħ) V)) ∧
      EqualTimeCyclic L (fun _ _ => smoothObs) V (seed T (gRen Zfast ħ) V (seedPhase T (gRen Zfast ħ) V)) ∧
      ¬ LatticeSignal L (fun _ _ => smoothObs) V (fun n => vac0 T (gRen Zfast ħ) n ()) := by
  refine ⟨smoothObs_separating, Zfast_renormalised' _, fun ħ hħ => ?_⟩
  choose V hV using fun n => exists_gowdyFlow T n (mul_pos hħ (Zfast_pos hħ n)) hL
  have hB : ∀ v, ∃ C, ∀ _n : ℕ, Slope C (smoothObs v) := fun v => (smoothObs_slope v).imp fun C h _ => h
  have hZ := Zfast_pos hħ
  have hx := Zfast_fast hħ
  exact ⟨V, hV, seedPhase_zero T (laws_of_flow hV), fast_seeds hħ hZ hL hV hx, fast_folium hħ hZ hL hV hx _, fast_equalTime hħ hZ hL hV hx hB,
    fast_not_signal hħ hZ hL hV hx hB⟩

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.fast_seeds
#print axioms RH.GravityLaw.RootIILimit.fast_folium
#print axioms RH.GravityLaw.RootIILimit.fast_equalTime
#print axioms RH.GravityLaw.RootIILimit.fast_all_but_signal
#print axioms RH.GravityLaw.RootIILimit.fast_no_core
#print axioms RH.GravityLaw.RootIILimit.Zfast_not_renormalised
#print axioms RH.GravityLaw.RootIILimit.fast_explicit
