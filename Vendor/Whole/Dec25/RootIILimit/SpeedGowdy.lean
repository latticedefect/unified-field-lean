import Vendor.Whole.Dec25.RootIILimit.SpeedEnergy
import Vendor.Whole.Dec25.RootIILimit.TimesLimit
import Vendor.Whole.Dec25.RootIILimit.Statement

/-!
# `UniformSpeed`, `UniformTimes` and the limit field for the Gowdy couplings `e^{−2τ}`, when `ħ Z ħ n` is at most of the size `1/n²`

* **`uniformSpeed_weak`, `uniformTimes_weak`**: for the couplings `gRen Z ħ`, `cCl ħ` themselves, which change with the time, with nothing assumed about the interacting theory, when
  `ħ Z ħ n (n + 1)² ≤ K` for all `n`, for insertions with a slope bounded in `n`. The logarithmic derivative of the coupling is `−2`, and the constant that carries the energy over a time `s`
  is `e^{2|s|}`, with no number of points in it.
* **`exists_isLimit_weak`**, **`gowdy_limit_weak`**: so the limit field with the nine clauses `LimitClauses` exists along a subsequence of every sequence of lattices, for `zWeak ħ n = 1/(1 + ħ(n+1)²)`, observables
  that distinguish the points of the table and the lattice evolutions. `zWeak_renormalised'`: this factor is allowed by `Renormalised'`; `zWeak_not_renormalised`: not by `Renormalised`.
* **What this is worth.** `ħ Z` is the size of the quantum fluctuations, and here it tends to `0` with the number of points at a fixed `ħ`. **`still_weak`**: if `ħ Z ħ n (n + 1)² → 0` every limit field stands still,
  `W τ = W σ`; **`not_clauses_weak`**: then all its fields commute, the clause `signal` fails, and it is not a field for Root II. For `zWeak`, where `ħ Z (n+1)²` tends to `1`, no such statement
  is proved, and none that the field moves. At the other end, `Z` larger than `√n`, `SliceNumbers.numbers_gowdy` has the fields become numbers. **For `Z = 1` `UniformSpeed` stays open.**
* `UniformEnergyUpTo ℓ` (a named proposition): the energy above the lowest one, times the rate, is at most a constant times `ℓ n`. `ℓ = 1` is `UniformEnergy`. **`uniformTimes_gowdy_of_upTo`**: if it holds
  and `ħ Z ħ n · ℓ n` is bounded, `UniformTimes` follows. With `ℓ n = 1 + log (n + 1)` (the theorem needs `1 ≤ ℓ n` for every `n`, which `log (n + 2)` fails at `n = 0`), the growth in the free analogue (`SpeedFree.sum_above_log` for the upper bound), it asks for
  `Z` of the size `1/log n`. Conditional.

Used by name: `uniformSpeed_of_size`, `uniformTimes_of_size`, `still_of_size`, `uniformSpeed_of_weighted` (`SpeedEnergy.lean`), `rateBound_gowdy`, `uniformTimes_gowdy_of_speed`,
`exists_isLimit_gowdy_of_speed` (`TimesLimit.lean`), `gRen_data`, `gRen_rate`, `gRen_eps` (`FlowUnique.lean`, `Root/`), `exists_separating_slope` (`TimesSmooth.lean`), `Renormalised'`,
`Renormalised'.exists_flow` (`Statement.lean`), `ext_dense`, `eq_of_inner` (`Gram.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

section gowdy

variable {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L)
include hħ hZ

/-- The logarithmic derivative of the Gowdy coupling is `−2`. -/
theorem logBound_gowdy : LogBound (gRen Z ħ) := fun _ => ⟨2, by norm_num, fun n r _ => by
  have hn := mul_pos hħ (hZ n)
  have h1 := (gRen_data (L := 1) n hn one_pos).1 r
  rw [h1.deriv, gRen_eps n hn.le, abs_div, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg (ħ * Z ħ n))]
  norm_num
  exact le_of_eq (by ring)⟩

include hL

/-- The size of the rate and of the coupling. -/
theorem size_gowdy (n : ℕ) (r : ℝ) : rate L (gRen Z ħ) (cCl ħ) n r ^ 2 * (1 + √(eps (gRen Z ħ) n 0)) =
    (ħ * Z ħ n * ((n : ℝ) + 1) ^ 2) * (ħ * Z ħ n + 1) / (4 * L ^ 2) := by
  have hn := mul_pos hħ (hZ n)
  rw [gRen_rate n hn hL, gRen_eps n hn.le, mul_zero, Real.exp_zero, Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hn.le]
  generalize ħ * Z ħ n = z at hn ⊢
  field_simp
  ring

theorem size_gowdy_le {K : ℝ} (n : ℕ) (hK : ħ * Z ħ n * ((n : ℝ) + 1) ^ 2 ≤ K) (r : ℝ) :
    rate L (gRen Z ħ) (cCl ħ) n r ^ 2 * (1 + √(eps (gRen Z ħ) n 0)) ≤ K * (K + 1) / (4 * L ^ 2) := by
  have hn := mul_pos hħ (hZ n)
  rw [size_gowdy hħ hZ hL]
  have h1 : ħ * Z ħ n ≤ K := le_trans (le_mul_of_one_le_right hn.le (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))) hK
  have h2 : 0 ≤ K := hn.le.trans h1
  gcongr

variable {A : ℕ → ℕ → Obs} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n))
  (hB : ∀ v, ∃ C, ∀ n, Slope C (A n v))
include hV hB

/-- **`UniformSpeed` for the Gowdy couplings, with nothing assumed about the interacting theory, when `ħ Z ħ n (n + 1)²` is bounded.** -/
theorem uniformSpeed_weak {K : ℝ} (hK : ∀ n : ℕ, ħ * Z ħ n * ((n : ℝ) + 1) ^ 2 ≤ K) :
    UniformSpeed L (gRen Z ħ) (cCl ħ) (fun _ => A) V (vac0 T (gRen Z ħ)) :=
  uniformSpeed_of_size T (fun n => ⟨_, (gRen_data n (mul_pos hħ (hZ n)) hL).1, (gRen_data n (mul_pos hħ (hZ n)) hL).2.1⟩)
    (fun n => (gRen_data n (mul_pos hħ (hZ n)) hL).2.2) hV hL (logBound_gowdy hħ hZ) hB fun _ => by
      have h0 : 0 ≤ K := le_trans (by have := mul_pos hħ (hZ 0); positivity) (hK 0)
      exact ⟨K * (K + 1) / (4 * L ^ 2), by positivity, fun n r _ => size_gowdy_le hħ hZ hL n (hK n) r⟩

/-- **`UniformTimes` for the Gowdy couplings, with nothing assumed about the interacting theory, when `ħ Z ħ n (n + 1)²` is bounded.** -/
theorem uniformTimes_weak {K : ℝ} (hK : ∀ n : ℕ, ħ * Z ħ n * ((n : ℝ) + 1) ^ 2 ≤ K) : UniformTimes L (fun _ => A) V (vac0 T (gRen Z ħ)) :=
  uniformTimes_gowdy_of_speed T hħ hZ hL hV (fun n v => (hB v).imp fun _ h => h n) (uniformSpeed_weak T hħ hZ hL hV hB hK)

/-- **The limit field of the Gowdy lattices, with nothing assumed about the interacting theory, when `ħ Z ħ n (n + 1)²` is bounded.** -/
theorem exists_isLimit_weak {K : ℝ} (hK : ∀ n : ℕ, ħ * Z ħ n * ((n : ℝ) + 1) ^ 2 ≤ K) (hA : ∀ v, ∃ C, ∀ n, ‖(A n v).1‖ ≤ C) {p : ℕ → ℕ} (hp : StrictMono p) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.IsLimit T (gRen Z ħ) (fun _ => A) V (p ∘ q) ∧ LimitClauses Q :=
  exists_isLimit_gowdy_of_speed T hħ hZ hL hV hA (fun n v => (hB v).imp fun _ h => h n) (uniformSpeed_weak T hħ hZ hL hV hB hK) hp

/-- **Where `ħ Z ħ n (n + 1)² → 0` every limit field stands still.** -/
theorem still_weak (hK : Tendsto (fun n : ℕ => ħ * Z ħ n * ((n : ℝ) + 1) ^ 2) atTop (𝓝 0)) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {Q : GowdyField L}
    (hQ : Q.IsLimit T (gRen Z ħ) (fun _ => A) V r) (hc : Dense (Submodule.span ℂ (range Q.state) : Set (Q.H 0))) (v : ℕ) (h : Test L) (τ σ : ℝ) :
    Q.W τ v h = Q.W σ v h := by
  have hS : ∀ R η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ s ∈ Icc (-R) R, rate L (gRen Z ħ) (cCl ħ) n s ^ 2 * (1 + √(eps (gRen Z ħ) n 0)) ≤ η := fun R η hη => by
    set k := min 1 (2 * L ^ 2 * η) with hk
    have hk0 : 0 < k := by positivity
    filter_upwards [hK.eventually_le_const hk0] with n hn s _
    refine (size_gowdy_le hħ hZ hL n hn s).trans ?_
    rw [div_le_iff₀ (by positivity)]
    have h1 : k ≤ 1 := min_le_left _ _
    have h2 : k ≤ 2 * L ^ 2 * η := min_le_right _ _
    nlinarith
  refine ext_dense hc fun w' => eq_of_inner hc fun w => ?_
  have h1 := still_of_size T (fun n => ⟨_, (gRen_data n (mul_pos hħ (hZ n)) hL).1, (gRen_data n (mul_pos hħ (hZ n)) hL).2.1⟩)
    (fun n => (gRen_data n (mul_pos hħ (hZ n)) hL).2.2) hV hL (logBound_gowdy hħ hZ) hB hS w' v h σ τ
  have h2 := (hQ w ((τ, v, h) :: w')).sub (hQ w ((σ, v, h) :: w'))
  have h3 : Tendsto (fun n => ⟪latState T L (gRen Z ħ) (r n) (fun _ => A) (V (r n)) w, latState T L (gRen Z ħ) (r n) (fun _ => A) (V (r n)) ((τ, v, h) :: w')⟫_ℂ -
      ⟪latState T L (gRen Z ħ) (r n) (fun _ => A) (V (r n)) w, latState T L (gRen Z ħ) (r n) (fun _ => A) (V (r n)) ((σ, v, h) :: w')⟫_ℂ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (h1.comp hr)
    rw [← inner_sub_right]
    refine (norm_inner_le_norm _ _).trans (le_of_eq ?_)
    simp only [latState_eq_act]
    rw [norm_act, norm_vac, one_mul]
    rfl
  exact sub_eq_zero.1 (tendsto_nhds_unique h2 h3)

/-- **So it is not a field for Root II**: all its fields commute, and the clause `signal` fails. -/
theorem not_clauses_weak (hK : Tendsto (fun n : ℕ => ħ * Z ħ n * ((n : ℝ) + 1) ^ 2) atTop (𝓝 0)) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) {Q : GowdyField L}
    (hQ : Q.IsLimit T (gRen Z ħ) (fun _ => A) V r) : ¬ Q.Clauses := fun H => by
  obtain ⟨v, u, h, k, τ, σ, -, hn⟩ := H.signal (1 / 2) (by norm_num) (by norm_num)
  refine hn ?_
  rw [still_weak T hħ hZ hL hV hB hK hr hQ H.cyclic v h τ σ]
  -- at one time the fields are multiplications
  refine ext_dense H.cyclic fun w' => eq_of_inner H.cyclic fun w => ?_
  refine tendsto_nhds_unique (hQ w ((σ, v, h) :: (σ, u, k) :: w')) ((hQ w ((σ, u, k) :: (σ, v, h) :: w')).congr fun n => ?_)
  congr 1
  have e : ∀ y, V (r n) σ 0 (V (r n) 0 σ y) = y := fun y => by
    have := congrArg (fun S : HN (r n + 1) ≃ₗᵢ[ℂ] HN (r n + 1) => S y) ((hV (r n)).comp σ 0 σ)
    rw [(hV (r n)).refl] at this
    exact this
  simp only [latState, latField]
  rw [e, e, phaseOp_add, phaseOp_add, add_comm (smear L A (r n) u k)]

end gowdy

/-! ## 2. An example -/

/-- A factor of the coupling of the size `1/(ħ n²)`. -/
def zWeak (ħ : ℝ) (n : ℕ) : ℝ := 1 / (1 + ħ * ((n : ℝ) + 1) ^ 2)

theorem zWeak_pos {ħ : ℝ} (hħ : 0 < ħ) (n : ℕ) : 0 < zWeak ħ n := by unfold zWeak; positivity

theorem zWeak_le {ħ : ℝ} (hħ : 0 < ħ) (n : ℕ) : ħ * zWeak ħ n * ((n : ℝ) + 1) ^ 2 ≤ 1 := by
  rw [zWeak, mul_one_div, div_mul_eq_mul_div, div_le_one (by positivity)]
  linarith

/-- **It is allowed by `Renormalised'`.** -/
theorem zWeak_renormalised' (f : ℕ → Obs) : Renormalised' zWeak (fun _ _ => f) f where
  Z_pos _ hħ n := zWeak_pos hħ n
  Z_classical n := by
    have h : ContinuousAt (fun ħ : ℝ => zWeak ħ n) 0 := by
      unfold zWeak
      exact ContinuousAt.div continuousAt_const (by fun_prop) (by simp)
    have h1 := h.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa [zWeak] using h1
  A_classical := ⟨fun _ _ _ => 1, fun _ _ _ => 0, fun _ _ => f, fun _ _ _ _ => one_pos, fun _ _ => tendsto_const_nhds, fun _ _ => tendsto_const_nhds,
    fun _ _ _ _ _ => by rw [one_mul, add_zero], fun ε hε => ⟨1, one_pos, fun _ _ _ _ _ _ => by rwa [sub_self, abs_zero]⟩⟩

/-- **It is not allowed by `Renormalised`.** -/
theorem zWeak_not_renormalised (A : ℝ → ℕ → ℕ → Obs) (f : ℕ → Obs) : ¬ Renormalised zWeak A f := fun H => by
  obtain ⟨δ, h1, h2⟩ := H.Z_classical (1 / 2) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / δ)
  have h3 := h2 (δ / 2) (half_pos h1) (half_lt_self h1) n
  have h4 : 1 ≤ δ / 2 * ((n : ℝ) + 1) ^ 2 := by
    have k1 : 2 ≤ n * δ := (div_le_iff₀ h1).1 hn
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h5 : zWeak (δ / 2) n ≤ 1 / 2 := by
    rw [zWeak]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have := (abs_lt.1 h3).1
  linarith

/-- **The Gowdy lattices with this factor have a limit field, with nothing assumed**, at every `ħ > 0`. -/
theorem gowdy_limit_weak (hL : 0 < L) : ∃ (f : ℕ → Obs) (V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)), Separating f ∧
    Renormalised' zWeak (fun _ _ => f) f ∧ (∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen zWeak ħ) (cCl ħ) n (V ħ n)) ∧
    ∀ ħ, 0 < ħ → UniformSpeed L (gRen zWeak ħ) (cCl ħ) (fun _ _ => f) (V ħ) (vac0 T (gRen zWeak ħ)) ∧
      UniformTimes L (fun _ _ => f) (V ħ) (vac0 T (gRen zWeak ħ)) ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧ ∃ Q : GowdyField L, Q.IsLimit T (gRen zWeak ħ) (fun _ _ => f) (V ħ) (p ∘ q) ∧ LimitClauses Q := by
  obtain ⟨f, hf, hs⟩ := exists_separating_slope
  have hR := zWeak_renormalised' f
  obtain ⟨V, hV⟩ := hR.exists_flow T hL
  have hB : ∀ v, ∃ C, ∀ _ : ℕ, Slope C (f v) := fun v => (hs v).imp fun _ h _ => h
  exact ⟨f, V, hf, hR, hV, fun ħ hħ => ⟨uniformSpeed_weak T (A := fun _ => f) hħ (zWeak_pos hħ) hL (hV ħ hħ) hB (zWeak_le hħ),
    uniformTimes_weak T (A := fun _ => f) hħ (zWeak_pos hħ) hL (hV ħ hħ) hB (zWeak_le hħ), fun p hp =>
      exists_isLimit_weak T (A := fun _ => f) hħ (zWeak_pos hħ) hL (hV ħ hħ) hB (zWeak_le hħ) (fun v => ⟨_, fun _ => le_rfl⟩) hp⟩⟩

/-! ## 3. An energy that grows with the number of points -/

section upTo

variable {ι : Type*} (g c : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (ω : ∀ n, ι → HN (n + 1))

variable (L) in
/-- **The energy above the lowest one, of the states made by insertions, is at most a multiple of `ℓ n`** on every bounded interval of times. -/
def UniformEnergyUpTo (ℓ : ℕ → ℝ) : Prop := ∀ (i : ι) (w : List (Insertion L)) (R : ℝ), ∃ E : ℝ, ∀ᶠ n in atTop, ∀ r ∈ Icc (-R) R,
  ∃ q : QN (n + 1), embN (n + 1) q = V n r 0 (act n A (V n) (ω n i) w) ∧ |rate L g c n r| * enN T n (eps g n r) q ≤ E * ℓ n

theorem upTo_one : UniformEnergyUpTo T L g c A V ω (fun _ => 1) ↔ UniformEnergy T L g c A V ω := by
  simp only [UniformEnergyUpTo, UniformEnergy, mul_one]

end upTo

/-- **`UniformTimes` for the Gowdy couplings when the energy above the lowest one grows at most like `ℓ n` and `ħ Z ħ n · ℓ n` is bounded.** Conditional on `UniformEnergyUpTo`. -/
theorem uniformTimes_gowdy_of_upTo {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hħ : 0 < ħ) (hZ : ∀ n, 0 < Z ħ n) (hL : 0 < L) {A : ℕ → ℕ → Obs}
    {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : ∀ n, IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n (V n)) (hB : ∀ v, ∃ C, ∀ n, Slope C (A n v))
    {ℓ : ℕ → ℝ} (hℓ : ∀ n, 1 ≤ ℓ n) {K : ℝ} (hK : ∀ n, ħ * Z ħ n * ℓ n ≤ K) (HE : UniformEnergyUpTo T L (gRen Z ħ) (cCl ħ) (fun _ => A) V (vac0 T (gRen Z ħ)) ℓ) :
    UniformTimes L (fun _ => A) V (vac0 T (gRen Z ħ)) := by
  have hn := fun n => mul_pos hħ (hZ n)
  have hz : ∀ n, Z ħ n ≤ K / ħ := fun n => by
    rw [le_div_iff₀ hħ, mul_comm]
    exact (le_mul_of_one_le_right (hn n).le (hℓ n)).trans (hK n)
  have hd : ∀ n, ∃ ε' : ℝ → ℝ, (∀ τ, HasDerivAt (eps (gRen Z ħ) n) (ε' τ) τ) ∧ Continuous ε' := fun n =>
    ⟨_, (gRen_data n (hn n) hL).1, (gRen_data n (hn n) hL).2.1⟩
  refine uniformTimes_gowdy_of_speed T hħ hZ hL hV (fun n v => (hB v).imp fun _ h => h n) (uniformSpeed_of_weighted T hd (fun n => (gRen_data n (hn n) hL).2.2)
    (fun _ _ => (norm_vac _ _ _).le) hL (rateBound_gowdy hħ hZ hL hz) hB fun i w R => ?_)
  obtain ⟨E, h1⟩ := HE i w R
  refine ⟨|E| * K / (2 * L), ?_⟩
  filter_upwards [h1] with n e1 r hr
  obtain ⟨q, h2, h3⟩ := e1 r hr
  refine ⟨q, h2, ?_⟩
  have h0 := hn n
  have hℓ0 : 0 ≤ ℓ n := zero_le_one.trans (hℓ n)
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h4 : |rate L (gRen Z ħ) (cCl ħ) n r| / ((n : ℝ) + 1) = ħ * Z ħ n / (2 * L) := by
    rw [gRen_rate n h0 hL, abs_of_nonneg (by positivity)]; field_simp
  calc rate L (gRen Z ħ) (cCl ħ) n r ^ 2 / ((n : ℝ) + 1) * enN T n (eps (gRen Z ħ) n r) q
      = |rate L (gRen Z ħ) (cCl ħ) n r| / ((n : ℝ) + 1) * (|rate L (gRen Z ħ) (cCl ħ) n r| * enN T n (eps (gRen Z ħ) n r) q) := by rw [← sq_abs]; ring
    _ ≤ ħ * Z ħ n / (2 * L) * (|E| * ℓ n) := by
        rw [h4]
        exact mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_right (le_abs_self E) hℓ0)) (by positivity)
    _ = |E| * (ħ * Z ħ n * ℓ n) / (2 * L) := by ring
    _ ≤ _ := by have := hK n; gcongr

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.uniformSpeed_weak
#print axioms RH.GravityLaw.RootIILimit.uniformTimes_weak
#print axioms RH.GravityLaw.RootIILimit.exists_isLimit_weak
#print axioms RH.GravityLaw.RootIILimit.still_weak
#print axioms RH.GravityLaw.RootIILimit.not_clauses_weak
#print axioms RH.GravityLaw.RootIILimit.gowdy_limit_weak
#print axioms RH.GravityLaw.RootIILimit.uniformTimes_gowdy_of_upTo
