import Vendor.Whole.Dec25.RootIILimit.Existence
import Vendor.Whole.Dec25.RootIILimit.TimesForm
import Vendor.Whole.Dec25.RootIILimit.TimesPhase

/-!
# `UniformTimes` from a bound of the energy above the lowest one; proved for couplings that do not depend on the time

`enN T n ε q`: the energy of `q` at the coupling `ε` above the lowest one, `E_ε(q) − λ_0(ε) ‖q‖²`, so the zero-point energy, which grows like the number of points, is
subtracted. The energy of the lattice theory at the time `r` is `rate(r) · enN`.

* `UniformEnergy` (a named proposition): the energy above the lowest one, of the states made by insertions on the starting vectors and carried to the time `r`, is
  bounded uniformly in the number of points, for `r` in any bounded interval.
  **For a coupling that depends on the time this may well fail.** In the analogue with real-valued fields (`H = ρ ∑ (p_i² + e^{−2τ}(φ_i − φ_{i+1})²)`, `ħ = L = 1`, lowest state at the
  time `0`) the energy above the lowest one at the time `1` was computed as `0.223, 0.274, 0.359, 0.447` for `16, 64, 256, 1024` points: it grows like `log n`. That is a computation in the
  analogue, not a statement about the table. The velocity of a smeared linear field stays bounded there (`1.317, 1.325, 1.326, 1.326`), which is why `UniformSpeed` is stated apart.
* `UniformSpeed` (a named proposition, weaker): the matrix elements of the commutator of the Hamiltonian with an insertion, between two such states, are bounded uniformly in
  the number of points. This is the velocity of the overlap whose continuity `UniformTimes` asks, so it is close to it.
* **`uniformSpeed_of_energy`**, **`uniformTimes_of_speed`**, **`uniformTimes_of_energy`**: for insertions with `Slope C` uniformly in `n` and a rate at most `M (n + 1)`,
  `UniformEnergy → UniformSpeed → UniformTimes`. The proof is the commutator form: `overlap_le`, `comm_le` and `smear_cost`; the powers of `n` cancel,
  `rate · γ ≤ M (n+1) · 2C²L²B²/(n+1)`.
* `insertion_energy`: one insertion takes the energy above the lowest one from `E` to at most `2 E + O(1/n)` before the rate, whatever the coupling and whatever `n`.
* **`uniformEnergy_static`, `uniformTimes_static`**: when the coupling of neighbouring points does not depend on the time (the rate may), both hold with nothing
  assumed about the interacting theory. The step from the time `0` to the time `r` is the one place where a coupling that depends on the time is different.

Used by name: `overlap_le`, `comm_le`, `energy_frozen` (`TimesForm.lean`), `phase_form`, `smear_cost` (`TimesPhase.lean`), `latSys`, `weakAt_of_flow`, `exists_coupC`,
`Sys.eq_V`, `Sys.exists_form` (`FlowUnique.lean`), `rayleigh`, `isGround_vac`, `IsGround.energy` (`ManyPoints/`), `UniformTimes`, `act` (`Words.lean`).
New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-- **The energy above the lowest one**, at the coupling `ε`, of a vector of the form domain of `n + 1` points. -/
def enN (n : ℕ) (ε : ℝ) (q : QN (n + 1)) : ℝ := energyN (n + 1) ε q - lamN T (n + 1) 0 ε * ‖embN (n + 1) q‖ ^ 2

theorem enN_eq (n : ℕ) (ε : ℝ) (q : QN (n + 1)) :
    enN T n ε q = (⟪q, formM (n + 1) ε q⟫_ℂ).re - (1 + lamN T (n + 1) 0 ε) * ‖embN (n + 1) q‖ ^ 2 := by
  rw [enN, ← re_inner_formM]; ring

theorem enN_nonneg (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (q : QN (n + 1)) : 0 ≤ enN T n ε q := by
  rw [enN_eq]; exact sub_nonneg.2 (rayleigh T (n + 1) hε q)

/-- The state of lowest energy has none above it. -/
theorem enN_vac (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : ∃ q, embN (n + 1) q = vac T (n + 1) hε ∧ enN T n ε q = 0 := by
  obtain ⟨q, h1, h2⟩ := isGround_vac T (n + 1) hε
  exact ⟨q, h1, by rw [enN_eq, IsGround.energy h1 h2, sub_self]⟩

/-! ## 1. One insertion -/

/-- **One insertion raises the energy above the lowest one little, whatever the number of points.** -/
theorem insertion_energy {B : ℕ → ℕ → Obs} {C b : ℝ} {n v : ℕ} (hB : Slope C (B n v)) (h : Test L) (hb : ∀ x, |h.1 x| ≤ b) :
    ∃ m m' : QN (n + 1) →L[ℂ] QN (n + 1), ∃ γ : ℝ, 0 ≤ γ ∧ ((n : ℝ) + 1) * γ ≤ 2 * C ^ 2 * (L ^ 2 * b ^ 2) ∧
      (∀ u, embN (n + 1) (m u) = phaseU (smear L B n v h) (embN (n + 1) u)) ∧
      (∀ u, embN (n + 1) (m' u) = (phaseU (smear L B n v h)).symm (embN (n + 1) u)) ∧
      ∀ ε u, enN T n ε (m u) + enN T n ε (m' u) ≤ 2 * enN T n ε u + 2 * γ * ‖embN (n + 1) u‖ ^ 2 := by
  obtain ⟨m, m', h1, h2, h3⟩ := phase_form T hB (wgt L n h) (smear L B n v h) fun z => smear_apply L B n v h z
  refine ⟨m, m', 2 * C ^ 2 * ∑ i, wgt L n h i ^ 2, ?_, ?_, h1, h2, fun ε u => ?_⟩
  · have := Finset.sum_nonneg fun (i : Fin (n + 1)) (_ : i ∈ Finset.univ) => sq_nonneg (wgt L n h i)
    positivity
  · have := mul_le_mul_of_nonneg_left (smear_cost n h hb) (show 0 ≤ 2 * C ^ 2 by positivity)
    linarith
  · have e1 : ‖embN (n + 1) (m u)‖ = ‖embN (n + 1) u‖ := by rw [h1, LinearIsometryEquiv.norm_map]
    have e2 : ‖embN (n + 1) (m' u)‖ = ‖embN (n + 1) u‖ := by rw [h2, LinearIsometryEquiv.norm_map]
    rw [enN_eq, enN_eq, enN_eq, e1, e2]
    linarith [h3 ε u]

/-! ## 2. The reduction -/

section reduction

variable {ι : Type*} (g c : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (ω : ∀ n, ι → HN (n + 1))

variable (L) in
/-- **The energy above the lowest one, of the states made by insertions, is bounded uniformly in the number of points on every bounded interval of times.** -/
def UniformEnergy : Prop := ∀ (i : ι) (w : List (Insertion L)) (R : ℝ), ∃ E : ℝ, ∀ᶠ n in atTop, ∀ r ∈ Icc (-R) R,
  ∃ q : QN (n + 1), embN (n + 1) q = V n r 0 (act n A (V n) (ω n i) w) ∧ |rate L g c n r| * enN T n (eps g n r) q ≤ E

variable (L) in
/-- The rate of the evolution is at most a multiple of the number of points, on every bounded interval of times. -/
def RateBound : Prop := ∀ R : ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ r ∈ Icc (-R) R, |rate L g c n r| ≤ M * ((n : ℝ) + 1)

variable {g c V ω} {B : ℕ → ℕ → Obs}

theorem en_latSys (n : ℕ) {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε') (hr : Continuous (rate L g c n)) (t : ℝ)
    (q : QN (n + 1)) : en (latSys T L g c n hd hc hr) t q = enN T n (eps g n t) q := by
  rw [en_eq, enN_eq]; rfl

variable (L g c V ω) in
/-- **The matrix elements of the commutator of the Hamiltonian with an insertion are bounded uniformly in the number of points**: at the times `r` near `τ`, between the
state with the insertion made at the time `τ` and the state without it, both carried to the time `r`. `p'`, `q'` are the two states multiplied by `e^{−iΦ}` and
`e^{iΦ}`; the lowest energy and the coupling of neighbouring points cancel in the difference. -/
def UniformSpeed : Prop := ∀ (i : ι) (w : List (Insertion L)) (v : ℕ) (h : Test L) (τ : ℝ), ∃ δ K : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ r, |r - τ| ≤ δ →
  ∃ p q p' q' : QN (n + 1), embN (n + 1) p = V n r 0 (latU n A (V n) (τ, v, h) (act n A (V n) (ω n i) w)) ∧
    embN (n + 1) q = V n r 0 (act n A (V n) (ω n i) w) ∧ embN (n + 1) p' = (phaseU (smear L (A τ) n v h)).symm (embN (n + 1) p) ∧
    embN (n + 1) q' = phaseU (smear L (A τ) n v h) (embN (n + 1) q) ∧
    |rate L g c n r| * ‖⟪p', formM (n + 1) (eps g n r) q⟫_ℂ - ⟪p, formM (n + 1) (eps g n r) q'⟫_ℂ‖ ≤ K

section laws

variable (hd : ∀ n, ∃ ε' : ℝ → ℝ, (∀ τ, HasDerivAt (eps g n) (ε' τ) τ) ∧ Continuous ε') (hr : ∀ n, Continuous (rate L g c n))
  (hV : ∀ n, IsLatticeFlow T L g c n (V n)) (hω : ∀ n i, ‖ω n i‖ ≤ 1)
include hd hr hV hω

/-- **`UniformTimes` from the bound of the commutator.** -/
theorem uniformTimes_of_speed (hB : ∀ n v, ∃ C, Slope C (B n v)) (HS : UniformSpeed L g c (fun _ => B) V ω) :
    UniformTimes L (fun _ => B) V ω := by
  intro i w v h τ η hη
  obtain ⟨δ₀, K₀, hδ₀, h1⟩ := HS i w v h τ
  set K := |K₀| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  refine ⟨min δ₀ (η ^ 2 / (2 * (K + 1))), by positivity, ?_⟩
  filter_upwards [h1] with n e1 τ' hτ'
  have hτ1 : |τ' - τ| < δ₀ := hτ'.trans_le (min_le_left _ _)
  have hτ2 : |τ' - τ| < η ^ 2 / (2 * (K + 1)) := hτ'.trans_le (min_le_right _ _)
  obtain ⟨ε', hd, hc⟩ := hd n
  set Y := latSys T L g c n hd hc (hr n) with hY
  obtain ⟨Cc, hCc⟩ := exists_coupC (n + 1)
  have hVY : ∀ t s, V n t s = Y.V t s := fun t s =>
    Y.eq_V Cc hCc (hV n).refl (hV n).continuous (fun σ x => weakAt_of_flow T hd hc (hr n) (hV n) Cc hCc σ x) t s
  set x := act n (fun _ => B) (V n) (ω n i) w with hx
  have nx : ‖x‖ ≤ 1 := by rw [hx, norm_act]; exact hω n i
  set U := phaseU (smear L B n v h) with hU
  obtain ⟨C, hC⟩ := hB n v
  obtain ⟨m, m', hm, hm', -⟩ := phase_form T hC (wgt L n h) (smear L B n v h) fun z => smear_apply L B n v h z
  have comp : ∀ r y, V n r τ (V n τ 0 y) = V n r 0 y := fun r y =>
    congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) ((hV n).comp 0 τ r)
  have inv0 : ∀ r y, V n r 0 (V n 0 r y) = y := fun r y => by
    have := congrArg (fun S : HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1) => S y) ((hV n).comp r 0 r)
    rw [(hV n).refl] at this
    exact this
  -- the two solutions
  set a : ℝ → HN (n + 1) := fun r => V n r 0 x with ha
  set u : ℝ → HN (n + 1) := fun r => V n r 0 (latU n (fun _ => B) (V n) (τ, v, h) x) with hu
  have hmem : ∀ r ∈ uIcc τ τ', |r - τ| ≤ δ₀ := fun r hr => (abs_sub_left_of_mem_uIcc hr).trans hτ1.le
  -- bounded in the form domain, at this number of points
  have hD : ∀ y : HN (n + 1), (∃ q, embN (n + 1) q = V n τ 0 y) → ∃ D, ∀ r ∈ uIcc τ τ', ∃ q, Y.j.emb q = V n r 0 y ∧ ‖q‖ ≤ D := by
    rintro y ⟨q, hq⟩
    obtain ⟨D, -, hD⟩ := Y.exists_form (max |τ| |τ'|)
    have ms : τ ∈ Icc (-(max |τ| |τ'|)) (max |τ| |τ'|) := abs_le.1 (le_max_left _ _)
    have mt : τ' ∈ Icc (-(max |τ| |τ'|)) (max |τ| |τ'|) := abs_le.1 (le_max_right _ _)
    refine ⟨D * ‖q‖, fun r hr => ?_⟩
    obtain ⟨q', k1, k2⟩ := hD τ ms r (uIcc_subset_Icc ms mt hr) q
    refine ⟨q', ?_, k2⟩
    rw [k1, ← hVY, ← comp]; exact congrArg _ hq
  obtain ⟨p₀, q₀, -, -, i1, i2, -⟩ := e1 τ (by rw [sub_self, abs_zero]; exact hδ₀.le)
  obtain ⟨D₁, hD₁⟩ := hD x ⟨q₀, i2⟩
  obtain ⟨D₂, hD₂⟩ := hD (latU n (fun _ => B) (V n) (τ, v, h) x) ⟨p₀, i1⟩
  have key := overlap_le Y Cc hCc (W := U) (m := m) (m' := m') hm hm' ((hV n).continuous 0 _) ((hV n).continuous 0 x)
    (weakAt_of_flow T hd hc (hr n) (hV n) Cc hCc 0 (latU n (fun _ => B) (V n) (τ, v, h) x))
    (weakAt_of_flow T hd hc (hr n) (hV n) Cc hCc 0 x) (s := τ) (t := τ') (D := max D₁ D₂) (K := K)
    (fun r hr => by obtain ⟨q, k1, k2⟩ := hD₂ r hr; exact ⟨q, k1, k2.trans (le_max_right _ _)⟩)
    (fun r hr => by obtain ⟨q, k1, k2⟩ := hD₁ r hr; exact ⟨q, k1, k2.trans (le_max_left _ _)⟩) (fun r hr p q hp hq => by
      obtain ⟨p₁, q₁, p₂, q₂, k1, k2, k3, k4, k5⟩ := e1 r (hmem r hr)
      obtain rfl : p₁ = p := embN_injective (k1.trans hp.symm)
      obtain rfl : q₁ = q := embN_injective (k2.trans hq.symm)
      obtain rfl : p₂ = m' p₁ := embN_injective (k3.trans (hm' _).symm)
      obtain rfl : q₂ = m q₁ := embN_injective (k4.trans (hm _).symm)
      refine le_trans (le_of_eq ?_) (k5.trans (le_abs_self _))
      have k6 : ⟪Y.j.emb (m' p₁), Y.j.emb q₁⟫_ℂ = ⟪Y.j.emb p₁, Y.j.emb (m q₁)⟫_ℂ := by
        have j1 : Y.j.emb (m' p₁) = U.symm (Y.j.emb p₁) := hm' p₁
        have j2 : Y.j.emb (m q₁) = U (Y.j.emb q₁) := hm q₁
        rw [j1, j2, ← U.inner_map_map (U.symm _), LinearIsometryEquiv.apply_symm_apply]
      rw [inner_hop, inner_hop, k6, sub_sub_sub_cancel_right])
  -- the two states through the overlap
  have f1 : ‖latU n (fun _ => B) (V n) (τ', v, h) x - latU n (fun _ => B) (V n) (τ, v, h) x‖ = ‖U (a τ') - u τ'‖ := by
    rw [← LinearIsometryEquiv.norm_map (V n τ' 0) (latU n (fun _ => B) (V n) (τ', v, h) x - _), map_sub]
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
  rw [f1]
  refine le_of_sq_le_sq ?_ hη.le
  rw [f3]
  have g5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans key)).1
  rw [lt_div_iff₀ (by positivity)] at hτ2
  nlinarith [abs_nonneg (τ' - τ)]

/-- **The commutator is bounded by the energy above the lowest one.** -/
theorem uniformSpeed_of_energy (hL : 0 < L) (hM : RateBound L g c) (hB : ∀ v, ∃ C, ∀ n, Slope C (B n v))
    (HE : UniformEnergy T L g c (fun _ => B) V ω) : UniformSpeed L g c (fun _ => B) V ω := by
  intro i w v h τ
  obtain ⟨C, hC⟩ := hB v
  obtain ⟨b, hb0, hb⟩ := test_bound hL h
  set R := |τ| + 1 with hR
  obtain ⟨M, hM0, hM⟩ := hM R
  obtain ⟨E₁, h1⟩ := HE i w R
  obtain ⟨E₂, h2⟩ := HE i ((τ, v, h) :: w) R
  set Γ := M * (2 * C ^ 2 * (L ^ 2 * b ^ 2)) with hΓ
  have hΓ0 : 0 ≤ Γ := by positivity
  refine ⟨1, 3 * (E₂ + E₁) + 8 * Γ, one_pos, ?_⟩
  filter_upwards [h1, h2] with n e1 e2 r hrτ
  have hrR : r ∈ Icc (-R) R := abs_le.1 (by have := abs_sub_abs_le_abs_sub r τ; linarith)
  obtain ⟨ε', hd, hc⟩ := hd n
  set Y := latSys T L g c n hd hc (hr n) with hY
  obtain ⟨m, m', γ, hγ0, hγ, hm, hm', hE⟩ := insertion_energy T (hC n) h hb
  obtain ⟨q, hq, k2⟩ := e1 r hrR
  obtain ⟨p, hp, k4⟩ := e2 r hrR
  refine ⟨p, q, m' p, m q, hp, hq, hm' p, hm q, ?_⟩
  have nx : ‖act n (fun _ => B) (V n) (ω n i) w‖ ≤ 1 := by rw [norm_act]; exact hω n i
  have k5 := comm_le Y (t := r) hm hm' hγ0 (fun q => by rw [en_latSys]; exact enN_nonneg T n (eps_nonneg g n r) q)
    (fun q => by rw [en_latSys, en_latSys, en_latSys]; exact hE _ q) p q
  have k6 : ⟪Y.j.emb (m' p), Y.j.emb q⟫_ℂ = ⟪Y.j.emb p, Y.j.emb (m q)⟫_ℂ := by
    have j1 : Y.j.emb (m' p) = (phaseU (smear L B n v h)).symm (Y.j.emb p) := hm' p
    have j2 : Y.j.emb (m q) = phaseU (smear L B n v h) (Y.j.emb q) := hm q
    rw [j1, j2, ← (phaseU (smear L B n v h)).inner_map_map (LinearIsometryEquiv.symm _ _), LinearIsometryEquiv.apply_symm_apply]
  rw [inner_hop, inner_hop, k6, sub_sub_sub_cancel_right, en_latSys, en_latSys] at k5
  have np : ‖Y.j.emb p‖ ≤ 1 := by
    have j1 : Y.j.emb p = _ := hp
    rw [j1, LinearIsometryEquiv.norm_map, norm_act]; exact hω n i
  have nq : ‖Y.j.emb q‖ ≤ 1 := by
    have j1 : Y.j.emb q = _ := hq
    rw [j1, LinearIsometryEquiv.norm_map]; exact nx
  have np2 : ‖Y.j.emb p‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) np
  have nq2 : ‖Y.j.emb q‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) nq
  have k6 : |rate L g c n r| * γ ≤ Γ := by
    refine (mul_le_mul_of_nonneg_right (hM n r hrR) hγ0).trans ?_
    rw [mul_assoc, hΓ]
    exact mul_le_mul_of_nonneg_left hγ hM0
  refine (mul_le_mul_of_nonneg_left k5 (abs_nonneg _)).trans ?_
  have e : |rate L g c n r| * (3 * (enN T n (eps g n r) p + enN T n (eps g n r) q) + 4 * γ * (‖Y.j.emb p‖ ^ 2 + ‖Y.j.emb q‖ ^ 2)) =
    3 * (|rate L g c n r| * enN T n (eps g n r) p + |rate L g c n r| * enN T n (eps g n r) q) +
      4 * (|rate L g c n r| * γ) * (‖Y.j.emb p‖ ^ 2 + ‖Y.j.emb q‖ ^ 2) := by ring
  refine (le_of_eq e).trans ?_
  have k10 : 4 * (|rate L g c n r| * γ) * (‖Y.j.emb p‖ ^ 2 + ‖Y.j.emb q‖ ^ 2) ≤ 4 * Γ * 2 := by gcongr; linarith
  linarith

/-- **`UniformTimes` from the energy above the lowest one.** -/
theorem uniformTimes_of_energy (hL : 0 < L) (hM : RateBound L g c) (hB : ∀ v, ∃ C, ∀ n, Slope C (B n v))
    (HE : UniformEnergy T L g c (fun _ => B) V ω) : UniformTimes L (fun _ => B) V ω :=
  uniformTimes_of_speed T hd hr hV hω (fun n v => (hB v).imp fun _ h => h n) (uniformSpeed_of_energy T hd hr hV hω hL hM hB HE)

end laws

end reduction

/-! ## 3. Couplings that do not depend on the time -/

section static

variable {g : ℕ → ℝ} {c : ℕ → ℝ → ℝ} {V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {B : ℕ → ℕ → Obs}

theorem eps_static (n : ℕ) (τ : ℝ) : HasDerivAt (eps (fun n _ => g n) n) ((fun _ => 0) τ) τ := hasDerivAt_const τ (epsL g n)

/-- The energy above the lowest one does not grow along the evolution. -/
theorem flow_energy_static {n : ℕ} (hr : Continuous (rate L (fun n _ => g n) c n)) (hV : IsLatticeFlow T L (fun n _ => g n) c n (V n)) (s t : ℝ)
    (q : QN (n + 1)) : ∃ q', embN (n + 1) q' = V n t s (embN (n + 1) q) ∧ enN T n (epsL g n) q' ≤ enN T n (epsL g n) q := by
  set Y := latSys T L (fun n _ => g n) c n (eps_static n) continuous_const hr with hY
  obtain ⟨Cc, hCc⟩ := exists_coupC (n + 1)
  have hVY : V n t s = Y.V t s := Y.eq_V Cc hCc hV.refl hV.continuous
    (fun σ x => weakAt_of_flow T (eps_static n) continuous_const hr hV Cc hCc σ x) t s
  obtain ⟨q', h1, h2⟩ := energy_frozen Y (fun _ => rfl) (fun _ _ => rfl) s t q
  rw [en_latSys, en_latSys] at h2
  exact ⟨q', by rw [hVY]; exact h1, h2⟩

variable (hr : ∀ n, Continuous (rate L (fun n _ => g n) c n)) (hV : ∀ n, IsLatticeFlow T L (fun n _ => g n) c n (V n))
  (hB : ∀ v, ∃ C, ∀ n, Slope C (B n v))
include hr hV hB

/-- **The states made by insertions have an energy above the lowest one of order `1/n` before the rate**, at every number of points. -/
theorem act_energy_static (hL : 0 < L) (w : List (Insertion L)) : ∃ E : ℝ, ∀ n, ∃ q : QN (n + 1),
    embN (n + 1) q = act n (fun _ => B) (V n) (vac0 T (fun n _ => g n) n ()) w ∧ ((n : ℝ) + 1) * enN T n (epsL g n) q ≤ E := by
  induction w with
  | nil =>
    refine ⟨0, fun n => ?_⟩
    obtain ⟨q, h1, h2⟩ := enN_vac T n (eps_nonneg (fun n _ => g n) n 0)
    exact ⟨q, h1, le_of_eq (by
      have h3 : enN T n (epsL g n) q = 0 := h2
      rw [h3, mul_zero])⟩
  | cons l w ih =>
    obtain ⟨τ, v, h⟩ := l
    obtain ⟨E, hE⟩ := ih
    obtain ⟨C, hC⟩ := hB v
    obtain ⟨b, hb0, hb⟩ := test_bound hL h
    refine ⟨2 * E + 2 * (2 * C ^ 2 * (L ^ 2 * b ^ 2)), fun n => ?_⟩
    obtain ⟨q, h1, h2⟩ := hE n
    obtain ⟨m, m', γ, hγ0, hγ, hm, hm', hW⟩ := insertion_energy T (hC n) h hb
    obtain ⟨q₁, h3, h4⟩ := flow_energy_static T (hr n) (hV n) 0 τ q
    obtain ⟨q₂, h5, h6⟩ := flow_energy_static T (hr n) (hV n) τ 0 (m q₁)
    refine ⟨q₂, by rw [h5, hm, h3, h1]; rfl, ?_⟩
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have nq : ‖embN (n + 1) q₁‖ ^ 2 ≤ 1 := by
      rw [h3, LinearIsometryEquiv.norm_map, h1, norm_act]
      exact pow_le_one₀ (norm_nonneg _) (norm_vac _ _ _).le
    have k1 := hW (epsL g n) q₁
    have k2 := enN_nonneg T n (epsL_nonneg g n) (m' q₁)
    have k3 : enN T n (epsL g n) q₂ ≤ 2 * enN T n (epsL g n) q + 2 * γ := by
      have : γ * ‖embN (n + 1) q₁‖ ^ 2 ≤ γ := mul_le_of_le_one_right hγ0 nq
      linarith
    calc ((n : ℝ) + 1) * enN T n (epsL g n) q₂ ≤ ((n : ℝ) + 1) * (2 * enN T n (epsL g n) q + 2 * γ) := mul_le_mul_of_nonneg_left k3 hn.le
      _ = 2 * (((n : ℝ) + 1) * enN T n (epsL g n) q) + 2 * (((n : ℝ) + 1) * γ) := by ring
      _ ≤ _ := by linarith

/-- **`UniformEnergy` holds when the coupling of neighbouring points does not depend on the time.** -/
theorem uniformEnergy_static (hL : 0 < L) (hM : RateBound L (fun n _ => g n) c) :
    UniformEnergy T L (fun n _ => g n) c (fun _ => B) V (vac0 T (fun n _ => g n)) := by
  rintro ⟨⟩ w R
  obtain ⟨E, hE⟩ := act_energy_static T hr hV hB hL w
  obtain ⟨M, hM0, hM⟩ := hM R
  refine ⟨M * E, Eventually.of_forall fun n r hrR => ?_⟩
  obtain ⟨q, h1, h2⟩ := hE n
  obtain ⟨q', h3, h4⟩ := flow_energy_static T (hr n) (hV n) 0 r q
  refine ⟨q', by rw [h3, h1], ?_⟩
  have k1 := enN_nonneg T n (epsL_nonneg g n) q
  calc |rate L (fun n _ => g n) c n r| * enN T n (epsL g n) q' ≤ M * ((n : ℝ) + 1) * enN T n (epsL g n) q :=
        mul_le_mul (hM n r hrR) h4 (enN_nonneg T n (epsL_nonneg g n) q') (by positivity)
    _ = M * (((n : ℝ) + 1) * enN T n (epsL g n) q) := by ring
    _ ≤ M * E := mul_le_mul_of_nonneg_left h2 hM0

/-- **`UniformTimes` holds when the coupling of neighbouring points does not depend on the time**, for the interacting lattice theory, with any rate of order `n` and any
insertions whose gradients are bounded uniformly in the number of points. -/
theorem uniformTimes_static (hL : 0 < L) (hM : RateBound L (fun n _ => g n) c) :
    UniformTimes L (fun _ => B) V (vac0 T (fun n _ => g n)) :=
  uniformTimes_of_energy T (fun n => ⟨fun _ => 0, eps_static n, continuous_const⟩) hr hV (fun _ _ => (norm_vac _ _ _).le) hL hM hB
    (uniformEnergy_static T hr hV hB hL hM)

end static

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.uniformTimes_of_speed
#print axioms RH.GravityLaw.RootIILimit.uniformSpeed_of_energy
#print axioms RH.GravityLaw.RootIILimit.uniformTimes_of_energy
#print axioms RH.GravityLaw.RootIILimit.uniformEnergy_static
#print axioms RH.GravityLaw.RootIILimit.uniformTimes_static
