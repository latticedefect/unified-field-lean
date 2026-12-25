import Vendor.Whole.Dec25.RootIILimit.TimesEnergy
import Vendor.Whole.Dec25.RootIILimit.SpeedForm
import Vendor.Whole.Dec25.RootIILimit.SpeedGround

/-!
# `UniformSpeed` from a weaker bound of the energy, and with nothing assumed for a class of couplings that change with the time

* `speed_le`: at one number of points and one time the matrix element of `UniformSpeed` is at most `2X/δ + 2G(δ + 3|rate|/(n+1))` for every `δ > 0`, where
  `rate² · enN/(n+1) ≤ X` for both states and `G = 2C²L² sup|h|²`.
* **`WeightedEnergy`** (a named proposition): `rate² · enN/(n + 1)` is bounded uniformly in `n`, for the states of `UniformEnergy`. It has one more factor `rate/(n+1)` than
  `UniformEnergy`. `weighted_of_uniform`: with `RateBound` it follows from `UniformEnergy`. **`uniformSpeed_of_weighted`**: with `RateBound` it gives `UniformSpeed`. For the Gowdy
  couplings the factor is `ħZ/2L`: with `Z` bounded below `WeightedEnergy` and `UniformEnergy` are the same and nothing is gained; with `Z → 0` something is.
* **`act_log`**: if the coupling of neighbouring points has a logarithmic derivative bounded by `Λ` on bounded intervals (`LogBound`), uniformly in `n`, the **whole** form (the zero-point
  energy counted in it) of every state made by insertions is, at every time of a bounded interval, at most a constant times `1 + λ_0(ε_n(0))`. The constant contains
  `e^{2ΛR}` for each step of the word, and no number of points.
* **`uniformSpeed_of_size`, `uniformTimes_of_size`**: so `UniformSpeed` and `UniformTimes` hold, with nothing assumed about the interacting theory, when `LogBound` holds and
  `rate² (1 + √ε_n(0))` is bounded uniformly in `n` (`SizeBound`). **What this class is**: the coupling may change with the time and may be arbitrarily large, but the rate is bounded, while
  the rate of the Gowdy lattices with `Z = 1` is of the size `n`. For a coupling that does not depend on the time `uniformTimes_static` is much stronger.
* **`still_of_size`**: if `rate² (1 + √ε_n(0)) → 0` the insertions do not depend on the time in the limit.

Used by name: `comm_le_root`, `Sys.exists_form_log` (`SpeedForm.lean`), `lamN_le_sqrt` (`SpeedGround.lean`), `UniformEnergy`, `UniformSpeed`, `RateBound`, `insertion_energy`, `en_latSys`,
`uniformTimes_of_speed` (`TimesEnergy.lean`), `overlap_le` (`TimesForm.lean`), `phase_form`, `smear_cost` (`TimesPhase.lean`), `latSys`, `weakAt_of_flow`, `exists_coupC`,
`Sys.eq_V` (`FlowUnique.lean`). The proof of `latU_sub_sq_le` is that of `uniformTimes_of_speed`, with the constants kept. New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-! ## 1. One number of points -/

section one

variable {g c : ℕ → ℝ → ℝ} {n : ℕ} {B : ℕ → ℕ → Obs}

/-- **The matrix element of the commutator, with the energy weighted by the rate.** -/
theorem speed_le {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hr : Continuous (rate L g c n)) {C b : ℝ} {v : ℕ}
    (hC : Slope C (B n v)) (h : Test L) (hb : ∀ x, |h.1 x| ≤ b) {X δ : ℝ} (hδ : 0 < δ) (r : ℝ) {p q p' q' : QN (n + 1)}
    (np : ‖embN (n + 1) p‖ ≤ 1) (nq : ‖embN (n + 1) q‖ ≤ 1) (hp' : embN (n + 1) p' = (phaseU (smear L B n v h)).symm (embN (n + 1) p))
    (hq' : embN (n + 1) q' = phaseU (smear L B n v h) (embN (n + 1) q)) (hXp : rate L g c n r ^ 2 / ((n : ℝ) + 1) * enN T n (eps g n r) p ≤ X)
    (hXq : rate L g c n r ^ 2 / ((n : ℝ) + 1) * enN T n (eps g n r) q ≤ X) :
    |rate L g c n r| * ‖⟪p', formM (n + 1) (eps g n r) q⟫_ℂ - ⟪p, formM (n + 1) (eps g n r) q'⟫_ℂ‖ ≤
      2 * X / δ + 2 * (2 * C ^ 2 * (L ^ 2 * b ^ 2)) * (δ + 3 * (|rate L g c n r| / ((n : ℝ) + 1))) := by
  set Y := latSys T L g c n hd hc hr with hY
  obtain ⟨m, m', γ, hγ0, hγ, hm, hm', hE⟩ := insertion_energy T hC h hb
  obtain rfl : p' = m' p := embN_injective (hp'.trans (hm' p).symm)
  obtain rfl : q' = m q := embN_injective (hq'.trans (hm q).symm)
  set ρ := |rate L g c n r| with hρ
  set G := 2 * C ^ 2 * (L ^ 2 * b ^ 2) with hG
  have hG0 : 0 ≤ G := by positivity
  have hρ0 : 0 ≤ ρ := abs_nonneg _
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set a := ρ / ((n : ℝ) + 1) with ha
  have ha0 : 0 ≤ a := by positivity
  have e1 := enN_nonneg T n (eps_nonneg g n r) p
  have e2 := enN_nonneg T n (eps_nonneg g n r) q
  have hX0 : 0 ≤ X := le_trans (by positivity) hXp
  rcases hρ0.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; positivity
  have ha1 : 0 < a := div_pos h0 hn
  set k := ⌈δ / a⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have hk2 : δ / a ≤ k := Nat.le_ceil _
  have hk3 : (k : ℝ) < δ / a + 1 := Nat.ceil_lt_add_one (by positivity)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have k5 := comm_le_root Y (t := r) hm hm' hγ0 (fun q => by rw [en_latSys]; exact enN_nonneg T n (eps_nonneg g n r) q)
    (fun q => by rw [en_latSys, en_latSys, en_latSys]; exact hE _ q) hk1 p q
  have k6 : ⟪Y.j.emb (m' p), Y.j.emb q⟫_ℂ = ⟪Y.j.emb p, Y.j.emb (m q)⟫_ℂ := by
    have j1 : Y.j.emb (m' p) = (phaseU (smear L B n v h)).symm (Y.j.emb p) := hm' p
    have j2 : Y.j.emb (m q) = phaseU (smear L B n v h) (Y.j.emb q) := hm q
    rw [j1, j2, ← (phaseU (smear L B n v h)).inner_map_map (LinearIsometryEquiv.symm _ _), LinearIsometryEquiv.apply_symm_apply]
  rw [inner_hop, inner_hop, k6, sub_sub_sub_cancel_right, en_latSys, en_latSys] at k5
  have np2 : ‖Y.j.emb p‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) np
  have nq2 : ‖Y.j.emb q‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) nq
  refine (mul_le_mul_of_nonneg_left k5 hρ0).trans ?_
  -- the energies
  have hw : ∀ e : ℝ, 0 ≤ e → rate L g c n r ^ 2 / ((n : ℝ) + 1) * e ≤ X → ρ * e / k ≤ X / δ := fun e he hx => by
    have h1 : rate L g c n r ^ 2 / ((n : ℝ) + 1) * e = a * (ρ * e) := by rw [ha, hρ, ← sq_abs]; ring
    rw [h1] at hx
    have h2 : δ ≤ k * a := by rwa [div_le_iff₀ ha1] at hk2
    rw [div_le_div_iff₀ hk0 hδ]
    calc ρ * e * δ ≤ ρ * e * (k * a) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = a * (ρ * e) * k := by ring
      _ ≤ X * k := mul_le_mul_of_nonneg_right hx hk0.le
  have h1 := hw _ e1 hXp
  have h2 := hw _ e2 hXq
  -- the cost of the insertion
  have h3 : ρ * γ ≤ a * G := by
    have : ρ * γ = a * (((n : ℝ) + 1) * γ) := by rw [ha]; field_simp
    rw [this]; exact mul_le_mul_of_nonneg_left hγ ha0
  have h4 : a * ((k : ℝ) + 2) ≤ δ + 3 * a := by
    have : a * k ≤ a * (δ / a + 1) := mul_le_mul_of_nonneg_left hk3.le ha0
    have e : a * (δ / a + 1) = δ + a := by field_simp
    linarith
  have h5 : ρ * (γ * (k + 2) * (‖Y.j.emb p‖ ^ 2 + ‖Y.j.emb q‖ ^ 2)) ≤ 2 * G * (δ + 3 * a) := by
    calc ρ * (γ * (k + 2) * (‖Y.j.emb p‖ ^ 2 + ‖Y.j.emb q‖ ^ 2)) = (ρ * γ) * (k + 2) * (‖Y.j.emb p‖ ^ 2 + ‖Y.j.emb q‖ ^ 2) := by ring
      _ ≤ (a * G) * (k + 2) * 2 := by gcongr; linarith
      _ = 2 * G * (a * (k + 2)) := by ring
      _ ≤ _ := by gcongr
  have e : ρ * ((enN T n (eps g n r) p + enN T n (eps g n r) q) / k + γ * (k + 2) * (‖Y.j.emb p‖ ^ 2 + ‖Y.j.emb q‖ ^ 2)) =
    ρ * enN T n (eps g n r) p / k + ρ * enN T n (eps g n r) q / k + ρ * (γ * (k + 2) * (‖Y.j.emb p‖ ^ 2 + ‖Y.j.emb q‖ ^ 2)) := by ring
  rw [e, show 2 * X / δ = X / δ + X / δ by ring]
  linarith

/-- **The displacement of an insertion between two times**, from a bound `K` of the matrix element between them. -/
theorem latU_sub_sq_le {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hr : Continuous (rate L g c n))
    {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L g c n V) {C : ℝ} {v : ℕ} (hC : Slope C (B n v)) (h : Test L) {x : HN (n + 1)}
    {τ τ' K : ℝ} (e1 : ∀ r ∈ uIcc τ τ', ∃ p q p' q' : QN (n + 1), embN (n + 1) p = V r 0 (latU n (fun _ => B) V (τ, v, h) x) ∧
      embN (n + 1) q = V r 0 x ∧ embN (n + 1) p' = (phaseU (smear L B n v h)).symm (embN (n + 1) p) ∧
      embN (n + 1) q' = phaseU (smear L B n v h) (embN (n + 1) q) ∧
      |rate L g c n r| * ‖⟪p', formM (n + 1) (eps g n r) q⟫_ℂ - ⟪p, formM (n + 1) (eps g n r) q'⟫_ℂ‖ ≤ K) :
    ‖latU n (fun _ => B) V (τ', v, h) x - latU n (fun _ => B) V (τ, v, h) x‖ ^ 2 ≤ 2 * (K * |τ' - τ|) := by
  set Y := latSys T L g c n hd hc hr with hY
  obtain ⟨Cc, hCc⟩ := exists_coupC (n + 1)
  have hVY : ∀ t s, V t s = Y.V t s := fun t s => Y.eq_V Cc hCc hV.refl hV.continuous (fun σ x => weakAt_of_flow T hd hc hr hV Cc hCc σ x) t s
  set U := phaseU (smear L B n v h) with hU
  obtain ⟨m, m', hm, hm', -⟩ := phase_form T hC (wgt L n h) (smear L B n v h) fun z => smear_apply L B n v h z
  have comp : ∀ r y, V r τ (V τ 0 y) = V r 0 y := fun r y => congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) (hV.comp 0 τ r)
  have inv0 : ∀ r y, V r 0 (V 0 r y) = y := fun r y => by
    have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) (hV.comp r 0 r)
    rw [hV.refl] at this
    exact this
  set a : ℝ → HN (n + 1) := fun r => V r 0 x with ha
  set u : ℝ → HN (n + 1) := fun r => V r 0 (latU n (fun _ => B) V (τ, v, h) x) with hu
  have hD : ∀ y : HN (n + 1), (∃ q, embN (n + 1) q = V τ 0 y) → ∃ D, ∀ r ∈ uIcc τ τ', ∃ q, Y.j.emb q = V r 0 y ∧ ‖q‖ ≤ D := by
    rintro y ⟨q, hq⟩
    obtain ⟨D, -, hD⟩ := Y.exists_form (max |τ| |τ'|)
    have ms : τ ∈ Icc (-(max |τ| |τ'|)) (max |τ| |τ'|) := abs_le.1 (le_max_left _ _)
    have mt : τ' ∈ Icc (-(max |τ| |τ'|)) (max |τ| |τ'|) := abs_le.1 (le_max_right _ _)
    refine ⟨D * ‖q‖, fun r hr => ?_⟩
    obtain ⟨q', k1, k2⟩ := hD τ ms r (uIcc_subset_Icc ms mt hr) q
    refine ⟨q', ?_, k2⟩
    rw [k1, ← hVY, ← comp]; exact congrArg _ hq
  obtain ⟨p₀, q₀, -, -, i1, i2, -⟩ := e1 τ left_mem_uIcc
  obtain ⟨D₁, hD₁⟩ := hD x ⟨q₀, i2⟩
  obtain ⟨D₂, hD₂⟩ := hD (latU n (fun _ => B) V (τ, v, h) x) ⟨p₀, i1⟩
  have key := overlap_le Y Cc hCc (W := U) (m := m) (m' := m') hm hm' (hV.continuous 0 _) (hV.continuous 0 x)
    (weakAt_of_flow T hd hc hr hV Cc hCc 0 (latU n (fun _ => B) V (τ, v, h) x))
    (weakAt_of_flow T hd hc hr hV Cc hCc 0 x) (s := τ) (t := τ') (D := max D₁ D₂) (K := K)
    (fun r hr => by obtain ⟨q, k1, k2⟩ := hD₂ r hr; exact ⟨q, k1, k2.trans (le_max_right _ _)⟩)
    (fun r hr => by obtain ⟨q, k1, k2⟩ := hD₁ r hr; exact ⟨q, k1, k2.trans (le_max_left _ _)⟩) (fun r hr p q hp hq => by
      obtain ⟨p₁, q₁, p₂, q₂, k1, k2, k3, k4, k5⟩ := e1 r hr
      obtain rfl : p₁ = p := embN_injective (k1.trans hp.symm)
      obtain rfl : q₁ = q := embN_injective (k2.trans hq.symm)
      obtain rfl : p₂ = m' p₁ := embN_injective (k3.trans (hm' _).symm)
      obtain rfl : q₂ = m q₁ := embN_injective (k4.trans (hm _).symm)
      refine le_trans (le_of_eq ?_) k5
      have k6 : ⟪Y.j.emb (m' p₁), Y.j.emb q₁⟫_ℂ = ⟪Y.j.emb p₁, Y.j.emb (m q₁)⟫_ℂ := by
        have j1 : Y.j.emb (m' p₁) = U.symm (Y.j.emb p₁) := hm' p₁
        have j2 : Y.j.emb (m q₁) = U (Y.j.emb q₁) := hm q₁
        rw [j1, j2, ← U.inner_map_map (U.symm _), LinearIsometryEquiv.apply_symm_apply]
      rw [inner_hop, inner_hop, k6, sub_sub_sub_cancel_right])
  have f1 : ‖latU n (fun _ => B) V (τ', v, h) x - latU n (fun _ => B) V (τ, v, h) x‖ = ‖U (a τ') - u τ'‖ := by
    rw [← LinearIsometryEquiv.norm_map (V τ' 0) (latU n (fun _ => B) V (τ', v, h) x - _), map_sub]
    congr 2
    exact inv0 τ' _
  have f2 : u τ = U (a τ) := inv0 τ _
  have f3 : ‖U (a τ') - u τ'‖ ^ 2 = -2 * (⟪u τ', U (a τ')⟫_ℂ - ⟪u τ, U (a τ)⟫_ℂ).re := by
    have g1 : ‖U (a τ') - u τ'‖ ^ 2 = ‖U (a τ')‖ ^ 2 - 2 * (⟪U (a τ'), u τ'⟫_ℂ).re + ‖u τ'‖ ^ 2 := @norm_sub_sq ℂ _ _ _ _ _ _
    have g2 : (⟪u τ, U (a τ)⟫_ℂ).re = ‖x‖ ^ 2 := by
      rw [f2]
      refine (inner_self_eq_norm_sq (𝕜 := ℂ) (U (a τ))).trans ?_
      rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    have g3 : ‖U (a τ')‖ = ‖x‖ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    have g4 : ‖u τ'‖ = ‖x‖ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    rw [g1, g3, g4, Complex.sub_re, g2, ← inner_conj_symm (U (a τ')), Complex.conj_re]
    ring
  rw [f1, f3]
  have g5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans key)).1
  linarith

end one

/-! ## 2. The weighted energy -/

section reduction

variable {ι : Type*} (g c : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (ω : ∀ n, ι → HN (n + 1))

variable (L) in
/-- **The energy above the lowest one, with the weight `rate/(n + 1)`**, is bounded uniformly in the number of points on every bounded interval of times. -/
def WeightedEnergy : Prop := ∀ (i : ι) (w : List (Insertion L)) (R : ℝ), ∃ E : ℝ, ∀ᶠ n in atTop, ∀ r ∈ Icc (-R) R,
  ∃ q : QN (n + 1), embN (n + 1) q = V n r 0 (act n A (V n) (ω n i) w) ∧ rate L g c n r ^ 2 / ((n : ℝ) + 1) * enN T n (eps g n r) q ≤ E

variable {g c A V ω} {B : ℕ → ℕ → Obs}

/-- It follows from `UniformEnergy`. -/
theorem weighted_of_uniform (hM : RateBound L g c) (HE : UniformEnergy T L g c A V ω) : WeightedEnergy T L g c A V ω := fun i w R => by
  obtain ⟨M, hM0, hM⟩ := hM R
  obtain ⟨E, h1⟩ := HE i w R
  refine ⟨M * E, ?_⟩
  filter_upwards [h1] with n e1 r hr
  obtain ⟨q, h2, h3⟩ := e1 r hr
  refine ⟨q, h2, ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h4 : |rate L g c n r| / ((n : ℝ) + 1) ≤ M := (div_le_iff₀ hn).2 (hM n r hr)
  have h5 := mul_nonneg (abs_nonneg (rate L g c n r)) (enN_nonneg T n (eps_nonneg g n r) q)
  calc rate L g c n r ^ 2 / ((n : ℝ) + 1) * enN T n (eps g n r) q
      = |rate L g c n r| / ((n : ℝ) + 1) * (|rate L g c n r| * enN T n (eps g n r) q) := by rw [← sq_abs]; ring
    _ ≤ M * E := mul_le_mul h4 h3 h5 hM0

section laws

variable (hd : ∀ n, ∃ ε' : ℝ → ℝ, (∀ τ, HasDerivAt (eps g n) (ε' τ) τ) ∧ Continuous ε') (hr : ∀ n, Continuous (rate L g c n))
include hd hr

/-- **`UniformSpeed` from the weighted energy.** -/
theorem uniformSpeed_of_weighted (hω : ∀ n i, ‖ω n i‖ ≤ 1) (hL : 0 < L) (hM : RateBound L g c) (hB : ∀ v, ∃ C, ∀ n, Slope C (B n v))
    (HE : WeightedEnergy T L g c (fun _ => B) V ω) : UniformSpeed L g c (fun _ => B) V ω := by
  intro i w v h τ
  obtain ⟨C, hC⟩ := hB v
  obtain ⟨b, hb0, hb⟩ := test_bound hL h
  set R := |τ| + 1 with hR
  obtain ⟨M, hM0, hM⟩ := hM R
  obtain ⟨E₁, h1⟩ := HE i w R
  obtain ⟨E₂, h2⟩ := HE i ((τ, v, h) :: w) R
  refine ⟨1, 2 * max E₁ E₂ / 1 + 2 * (2 * C ^ 2 * (L ^ 2 * b ^ 2)) * (1 + 3 * M), one_pos, ?_⟩
  filter_upwards [h1, h2] with n e1 e2 r hrτ
  have hrR : r ∈ Icc (-R) R := abs_le.1 (by have := abs_sub_abs_le_abs_sub r τ; linarith)
  obtain ⟨ε', hd, hc⟩ := hd n
  obtain ⟨m, m', -, -, -, hm, hm', -⟩ := insertion_energy T (hC n) h hb
  obtain ⟨q, hq, k2⟩ := e1 r hrR
  obtain ⟨p, hp, k4⟩ := e2 r hrR
  refine ⟨p, q, m' p, m q, hp, hq, hm' p, hm q, ?_⟩
  refine (speed_le T hd hc (hr n) (hC n) h hb one_pos r (by rw [hp, LinearIsometryEquiv.norm_map, norm_act]; exact hω n i)
    (by rw [hq, LinearIsometryEquiv.norm_map, norm_act]; exact hω n i) (hm' p) (hm q) (k4.trans (le_max_right _ _)) (k2.trans (le_max_left _ _))).trans ?_
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h4 : |rate L g c n r| / ((n : ℝ) + 1) ≤ M := (div_le_iff₀ hn).2 (hM n r hrR)
  gcongr

end laws

end reduction

/-! ## 3. The whole form of the states made by insertions -/

/-- **The logarithmic derivative of the coupling is bounded on bounded intervals of times, uniformly in the number of points.** -/
def LogBound (g : ℕ → ℝ → ℝ) : Prop := ∀ R : ℝ, ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ n, ∀ r ∈ Icc (-R) R, |deriv (eps g n) r| ≤ Λ * eps g n r

section growth

variable {g c : ℕ → ℝ → ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {B : ℕ → ℕ → Obs}
  (hd : ∀ n, ∃ ε' : ℝ → ℝ, (∀ τ, HasDerivAt (eps g n) (ε' τ) τ) ∧ Continuous ε') (hr : ∀ n, Continuous (rate L g c n))
  (hV : ∀ n, IsLatticeFlow T L g c n (V n))
include T hd hr hV

/-- The whole form between two times. -/
theorem flow_log {R Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : ∀ n, ∀ r ∈ Icc (-R) R, |deriv (eps g n) r| ≤ Λ * eps g n r) (n : ℕ) {s t : ℝ} (hs : s ∈ Icc (-R) R)
    (ht : t ∈ Icc (-R) R) (q : QN (n + 1)) : ∃ q', embN (n + 1) q' = V n t s (embN (n + 1) q) ∧
      (⟪q', formM (n + 1) (eps g n t) q'⟫_ℂ).re ≤ Real.exp (Λ * (2 * R)) * (⟪q, formM (n + 1) (eps g n s) q⟫_ℂ).re := by
  obtain ⟨ε', hd, hc⟩ := hd n
  set Y := latSys T L g c n hd hc (hr n) with hY
  obtain ⟨Cc, hCc⟩ := exists_coupC (n + 1)
  have hVY : V n t s = Y.V t s := Y.eq_V Cc hCc (hV n).refl (hV n).continuous (fun σ x => weakAt_of_flow T hd hc (hr n) (hV n) Cc hCc σ x) t s
  obtain ⟨q', h1, h2⟩ := Y.exists_form_log hΛ0 (fun r hr => by have := hΛ n r hr; rwa [(hd r).deriv] at this) hs ht q
  refine ⟨q', by rw [hVY]; exact h1, h2.trans ?_⟩
  have h3 : 0 ≤ (⟪q, formM (n + 1) (eps g n s) q⟫_ℂ).re := (sq_nonneg _).trans (norm_sq_le_inner (one_le_formM (n + 1) (eps_nonneg g n s)) q)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hΛ0)) h3
  rw [abs_le]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]

/-- **The whole form of the states made by insertions, at every time of a bounded interval**, is at most a multiple of that of the lowest state of the time `0`. -/
theorem act_log (hL : 0 < L) (hlog : LogBound g) (hB : ∀ v, ∃ C, ∀ n, Slope C (B n v)) (w : List (Insertion L)) : ∀ R : ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ r ∈ Icc (-R) R,
    ∃ q : QN (n + 1), embN (n + 1) q = V n r 0 (act n (fun _ => B) (V n) (vac0 T g n ()) w) ∧
      (⟪q, formM (n + 1) (eps g n r) q⟫_ℂ).re ≤ C * (1 + lamN T (n + 1) 0 (eps g n 0)) := by
  induction w with
  | nil =>
    intro R
    obtain ⟨Λ, h0, hΛ⟩ := hlog R
    refine ⟨Real.exp (Λ * (2 * R)), by positivity, fun n r hrR => ?_⟩
    obtain ⟨q, h1, h2⟩ := isGround_vac T (n + 1) (eps_nonneg g n 0)
    have h3 := IsGround.energy h1 h2
    rw [h1, norm_vac, one_pow, mul_one] at h3
    have hR : 0 ≤ R := by linarith [hrR.1, hrR.2]
    obtain ⟨q', h4, h5⟩ := flow_log T hd hr hV h0 hΛ n (s := 0) ⟨by linarith, hR⟩ hrR q
    exact ⟨q', by rw [h4, h1]; rfl, by rw [h3] at h5; exact h5⟩
  | cons l w ih =>
    intro R
    obtain ⟨τ, v, h⟩ := l
    obtain ⟨C₀, hC0, hC⟩ := ih (max R |τ|)
    obtain ⟨Λ, h0, hΛ⟩ := hlog (max R |τ|)
    obtain ⟨S, hS⟩ := hB v
    obtain ⟨b, hb0, hb⟩ := test_bound hL h
    set G := 2 * S ^ 2 * (L ^ 2 * b ^ 2) with hG
    have hG0 : 0 ≤ G := by positivity
    refine ⟨Real.exp (Λ * (2 * max R |τ|)) * (2 * C₀ + 2 * G), by positivity, fun n r hrR => ?_⟩
    have mτ : τ ∈ Icc (-(max R |τ|)) (max R |τ|) := abs_le.1 (le_max_right _ _)
    have mr : r ∈ Icc (-(max R |τ|)) (max R |τ|) := ⟨(neg_le_neg (le_max_left _ _)).trans hrR.1, hrR.2.trans (le_max_left _ _)⟩
    obtain ⟨q, h1, h2⟩ := hC n τ mτ
    obtain ⟨m, m', hm, hm', hE⟩ := phase_form T (hS n) (wgt L n h) (smear L B n v h) fun z => smear_apply L B n v h z
    obtain ⟨q', h3, h4⟩ := flow_log T hd hr hV h0 hΛ n mτ mr (m q)
    refine ⟨q', ?_, h4.trans ?_⟩
    · have h5 := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S (phaseU (smear L B n v h) (V n τ 0 (act n (fun _ => B) (V n) (vac0 T g n ()) w))))
        ((hV n).comp τ 0 r)
      rw [h3, hm, h1]
      exact h5.symm
    · rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have k1 := hE (eps g n τ) q
      have k2 : 0 ≤ (⟪m' q, formM (n + 1) (eps g n τ) (m' q)⟫_ℂ).re := (sq_nonneg _).trans (norm_sq_le_inner (one_le_formM (n + 1) (eps_nonneg g n τ)) _)
      have k3 : ‖embN (n + 1) q‖ ^ 2 = 1 := by
        rw [h1, LinearIsometryEquiv.norm_map, norm_act, vac0, norm_vac, one_pow]
      have k4 : ∑ i, wgt L n h i ^ 2 ≤ L ^ 2 * b ^ 2 := by
        have k5 := smear_cost n h hb
        have k6 := Finset.sum_nonneg fun (i : Fin (n + 1)) (_ : i ∈ Finset.univ) => sq_nonneg (wgt L n h i)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have k7 : 2 * S ^ 2 * ∑ i, wgt L n h i ^ 2 ≤ G := by rw [hG]; gcongr
      have k8 : 0 ≤ lamN T (n + 1) 0 (eps g n 0) := le_trans (by positivity) (lamN_lower_bound T (n + 1) (eps_nonneg g n 0) 0)
      rw [k3, mul_one] at k1
      nlinarith [mul_nonneg hG0 k8]

end growth

/-! ## 4. Couplings that change with the time -/

variable (L) in
/-- **The rate is bounded, and small where the coupling is large**: `rate² (1 + √ε_n(0))` is bounded uniformly in the number of points. -/
def SizeBound (g c : ℕ → ℝ → ℝ) : Prop := ∀ R : ℝ, ∃ E : ℝ, 0 ≤ E ∧ ∀ n, ∀ r ∈ Icc (-R) R, rate L g c n r ^ 2 * (1 + √(eps g n 0)) ≤ E

/-- The lowest energy per point. -/
theorem ground_per_point : ∃ K : ℝ, 0 ≤ K ∧ ∀ {κ : Type*} (T : WaveSystem κ) (n : ℕ) {ε : ℝ}, 0 ≤ ε →
    1 + lamN T (n + 1) 0 ε ≤ K * ((n : ℝ) + 1) * (1 + √ε) := by
  obtain ⟨K, hK0, hK⟩ := lamN_le_sqrt
  refine ⟨1 + K, by positivity, fun {κ} T n ε hε => ?_⟩
  have h1 := hK T (n + 1) hε
  push_cast at h1
  have h2 : √(1 + ε) ≤ 1 + √ε := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [Real.sq_sqrt hε, Real.sqrt_nonneg ε]⟩
  have h3 : (1 : ℝ) ≤ ((n : ℝ) + 1) * (1 + √ε) := by
    have := Real.sqrt_nonneg ε
    nlinarith [Nat.cast_nonneg (α := ℝ) n, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) this]
  have h4 : K * ((n : ℝ) + 1) * √(1 + ε) ≤ K * ((n : ℝ) + 1) * (1 + √ε) := by gcongr
  nlinarith

section size

variable {g c : ℕ → ℝ → ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {B : ℕ → ℕ → Obs}
  (hd : ∀ n, ∃ ε' : ℝ → ℝ, (∀ τ, HasDerivAt (eps g n) (ε' τ) τ) ∧ Continuous ε') (hr : ∀ n, Continuous (rate L g c n))
  (hV : ∀ n, IsLatticeFlow T L g c n (V n)) (hL : 0 < L) (hlog : LogBound g) (hB : ∀ v, ∃ C, ∀ n, Slope C (B n v))
include hd hr hV hL hlog hB

/-- The weighted energy of a state made by insertions, against `rate² (1 + √ε(0))`. -/
theorem act_weighted (w : List (Insertion L)) (R : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ∀ r ∈ Icc (-R) R, ∃ q : QN (n + 1),
    embN (n + 1) q = V n r 0 (act n (fun _ => B) (V n) (vac0 T g n ()) w) ∧
      rate L g c n r ^ 2 / ((n : ℝ) + 1) * enN T n (eps g n r) q ≤ C * (rate L g c n r ^ 2 * (1 + √(eps g n 0))) := by
  obtain ⟨C, hC0, hC⟩ := act_log T hd hr hV hL hlog hB w R
  obtain ⟨K, hK0, hK⟩ := ground_per_point
  refine ⟨C * K, by positivity, fun n r hrR => ?_⟩
  obtain ⟨q, h1, h2⟩ := hC n r hrR
  refine ⟨q, h1, ?_⟩
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have k8 : 0 ≤ lamN T (n + 1) 0 (eps g n r) := le_trans (by positivity) (lamN_lower_bound T (n + 1) (eps_nonneg g n r) 0)
  have h3 : enN T n (eps g n r) q ≤ C * (K * ((n : ℝ) + 1) * (1 + √(eps g n 0))) := by
    rw [enN_eq]
    have h4 := mul_le_mul_of_nonneg_left (hK T n (eps_nonneg g n 0)) hC0
    have h5 : 0 ≤ (1 + lamN T (n + 1) 0 (eps g n r)) * ‖embN (n + 1) q‖ ^ 2 := by positivity
    linarith
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- **`UniformSpeed` with nothing assumed about the interacting theory**, for couplings that change with the time. -/
theorem uniformSpeed_of_size (hS : SizeBound L g c) : UniformSpeed L g c (fun _ => B) V (vac0 T g) := by
  refine uniformSpeed_of_weighted T hd hr (fun _ _ => (norm_vac _ _ _).le) hL (fun R => ?_) hB ?_
  · obtain ⟨E, hE0, hE⟩ := hS R
    refine ⟨√E, Real.sqrt_nonneg _, fun n r hrR => ?_⟩
    have h1 : |rate L g c n r| ≤ √E := Real.abs_le_sqrt (le_trans (le_mul_of_one_le_right (sq_nonneg _) (by linarith [Real.sqrt_nonneg (eps g n 0)])) (hE n r hrR))
    exact h1.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  · rintro ⟨⟩ w R
    obtain ⟨C, hC0, hC⟩ := act_weighted T hd hr hV hL hlog hB w R
    obtain ⟨E, hE0, hE⟩ := hS R
    refine ⟨C * E, Eventually.of_forall fun n r hrR => ?_⟩
    obtain ⟨q, h1, h2⟩ := hC n r hrR
    exact ⟨q, h1, h2.trans (mul_le_mul_of_nonneg_left (hE n r hrR) hC0)⟩

/-- **`UniformTimes` with nothing assumed about the interacting theory**, for couplings that change with the time. -/
theorem uniformTimes_of_size (hS : SizeBound L g c) : UniformTimes L (fun _ => B) V (vac0 T g) :=
  uniformTimes_of_speed T hd hr hV (fun _ _ => (norm_vac _ _ _).le) (fun n v => (hB v).imp fun _ h => h n) (uniformSpeed_of_size T hd hr hV hL hlog hB hS)

/-- **Where `rate² (1 + √ε(0))` tends to `0` the insertions stand still in the limit.** -/
theorem still_of_size (hS : ∀ R η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ r ∈ Icc (-R) R, rate L g c n r ^ 2 * (1 + √(eps g n 0)) ≤ η) (w : List (Insertion L)) (v : ℕ)
    (h : Test L) (τ τ' : ℝ) : Tendsto (fun n => ‖latU n (fun _ => B) (V n) (τ', v, h) (act n (fun _ => B) (V n) (vac0 T g n ()) w) -
      latU n (fun _ => B) (V n) (τ, v, h) (act n (fun _ => B) (V n) (vac0 T g n ()) w)‖) atTop (𝓝 0) := by
  set R := max |τ| |τ'| with hR
  have ms : τ ∈ Icc (-R) R := abs_le.1 (le_max_left _ _)
  have mt : τ' ∈ Icc (-R) R := abs_le.1 (le_max_right _ _)
  obtain ⟨C₁, h10, h1⟩ := act_weighted T hd hr hV hL hlog hB w R
  obtain ⟨C₂, h20, h2⟩ := act_weighted T hd hr hV hL hlog hB ((τ, v, h) :: w) R
  obtain ⟨S, hSl⟩ := hB v
  obtain ⟨b, hb0, hb⟩ := test_bound hL h
  set G := 2 * S ^ 2 * (L ^ 2 * b ^ 2) with hG
  have hG0 : 0 ≤ G := by positivity
  set D := 2 * (C₁ + C₂) + 8 * G with hD
  have hD0 : 0 ≤ D := by positivity
  rw [Metric.tendsto_nhds]
  intro η hη
  -- `K = D δ`
  set δ := η ^ 2 / (4 * (D * |τ' - τ| + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [hS R (δ ^ 2) (by positivity)] with n hn
  obtain ⟨ε', hd', hc'⟩ := hd n
  have key := latU_sub_sq_le T hd' hc' (hr n) (hV n) (hSl n) h (x := act n (fun _ => B) (V n) (vac0 T g n ()) w) (τ := τ) (τ' := τ') (K := D * δ) fun r hr' => by
    have hrR := uIcc_subset_Icc ms mt hr'
    obtain ⟨m, m', -, -, -, hm, hm', -⟩ := insertion_energy T (hSl n) h hb
    obtain ⟨q, hq, k2⟩ := h1 n r hrR
    obtain ⟨p, hp, k4⟩ := h2 n r hrR
    refine ⟨p, q, m' p, m q, hp, hq, hm' p, hm q, ?_⟩
    have hz := hn r hrR
    have hz0 : 0 ≤ rate L g c n r ^ 2 * (1 + √(eps g n 0)) := by positivity
    have x1 : C₁ * (rate L g c n r ^ 2 * (1 + √(eps g n 0))) ≤ (C₁ + C₂) * δ ^ 2 := by gcongr; linarith
    have x2 : C₂ * (rate L g c n r ^ 2 * (1 + √(eps g n 0))) ≤ (C₁ + C₂) * δ ^ 2 := by gcongr; linarith
    refine (speed_le T hd' hc' (hr n) (hSl n) h hb hδ0 r (by rw [hp, LinearIsometryEquiv.norm_map, norm_act]; exact (norm_vac _ _ _).le)
      (by rw [hq, LinearIsometryEquiv.norm_map, norm_act]; exact (norm_vac _ _ _).le) (hm' p) (hm q) (k4.trans x2) (k2.trans x1)).trans ?_
    have a1 : |rate L g c n r| ≤ δ := by
      refine abs_le_of_sq_le_sq ?_ hδ0.le
      exact (le_mul_of_one_le_right (sq_nonneg _) (by linarith [Real.sqrt_nonneg (eps g n 0)])).trans hz
    have a2 : |rate L g c n r| / ((n : ℝ) + 1) ≤ δ := (div_le_self (abs_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans a1
    have a3 : 2 * ((C₁ + C₂) * δ ^ 2) / δ = 2 * (C₁ + C₂) * δ := by field_simp
    rw [a3]
    calc 2 * (C₁ + C₂) * δ + 2 * G * (δ + 3 * (|rate L g c n r| / ((n : ℝ) + 1))) ≤ 2 * (C₁ + C₂) * δ + 2 * G * (δ + 3 * δ) := by gcongr
      _ = D * δ := by rw [hD]; ring
  rw [dist_zero_right, norm_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hη.le (key.trans_lt ?_)
  have e : 2 * (D * δ * |τ' - τ|) = η ^ 2 * (D * |τ' - τ| / (2 * (D * |τ' - τ| + 1))) := by rw [hδ]; field_simp; ring
  rw [e]
  have h3 : 0 ≤ D * |τ' - τ| := by positivity
  refine mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).2 (by linarith))

end size

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.speed_le
#print axioms RH.GravityLaw.RootIILimit.uniformSpeed_of_weighted
#print axioms RH.GravityLaw.RootIILimit.act_log
#print axioms RH.GravityLaw.RootIILimit.uniformSpeed_of_size
#print axioms RH.GravityLaw.RootIILimit.uniformTimes_of_size
#print axioms RH.GravityLaw.RootIILimit.still_of_size
