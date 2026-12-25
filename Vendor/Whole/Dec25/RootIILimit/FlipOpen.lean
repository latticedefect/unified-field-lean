import Vendor.Whole.Dec25.RootIILimit.FlipLaw

/-!
# The open input read through the balance of heat

`UniformEnergy` asks that the heat of the states made by insertions is bounded uniformly in the number of points; `UniformSpeed` asks for the matrix elements of `[H, e^{iΦ}]`.

* **`UniformExchange`** (a named proposition, **not proved** for the Gowdy couplings): the heat that one insertion gives to, or takes from, a state is bounded uniformly in the number of points:
  `rate · |heat(e^{iΦ} x) − heat(x)| ≤ K`, for `x` a sum of the two states of `UniformSpeed` with a phase between them. The heat of `x` itself may grow with `n`.
* **`uniformSpeed_of_exchange`**, **`uniformTimes_of_exchange`**: `UniformExchange → UniformSpeed → UniformTimes`, for insertions with a slope and any couplings of class `C¹`.
  **What this is**: polarisation. `UniformExchange` is the diagonal form of `UniformSpeed`, in terms of heat only, so it is not a weaker input; it says which heat has to be bounded. The
  first law does not prove it.
* **`flip_limit`**: under the clause on the evolution (`EvolutionClause`, `Statement.lean`) the probability that the lowest state of the time `0` has flipped at the time `τ` converges, to
  `1 − ‖⟪Ω τ, U τ 0 Ω 0⟫‖²`: the flips are what the evolution of the limit field does to the reference states.
* **`UniformFlips`** (a named proposition, not proved): that probability stays away from `1`, uniformly in the number of points. `reference_overlap_pos`: then `⟪Ω τ, U τ 0 Ω 0⟫ ≠ 0`.

Computed, not proved, in the free analogue `H = ρ ∑ (p_i² + e^(−2τ)(φ_i − φ_{i+1})²)`, `ħ = L = 1`, the mode with no frequency left out, `16` to `4096` points, from `0` to `τ = 1`: the heat
grows like `log n` (`0.223, 0.274, 0.359, 0.447, 0.528`), the number of flipped quanta (`0.0510, 0.0471, 0.0472, 0.0472, 0.0472`), its entropy (`0.310, 0.294, 0.297, 0.298, 0.298`) and
the probability of having left the lowest state (`0.0251, 0.0232, 0.0232, 0.0232, 0.0232`) do not. The heat for each quantum, and the heat less a temperature times the entropy, grow.

Used by name: `UniformSpeed`, `uniformTimes_of_speed` (`TimesEnergy.lean`), `phase_form` (`TimesPhase.lean`), `exists_path` (`FlipLaw.lean`), `EvolutionClause`, `latRef`
(`Statement.lean`), `flipProb` (`FlipHeat.lean`). New: the statements above.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ}

/-! ## 1. The heat that one insertion exchanges -/

section exchange

variable {ι : Type*} (g c : ℕ → ℝ → ℝ) (A : ℝ → ℕ → ℕ → Obs) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (ω : ∀ n, ι → HN (n + 1))

/-- **Polarisation of a commutator**: for a symmetric `M` and any `m` the matrix element of `M − m† M m` is at most half the larger of its two diagonal values at `p ± a q`, `|a| = 1`. -/
theorem polar_exchange {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℂ Q] {M m : Q →L[ℂ] Q} (sM : ∀ x y, ⟪M x, y⟫_ℂ = ⟪x, M y⟫_ℂ) (p q : Q) {K : ℝ}
    (h : ∀ a : ℂ, ‖a‖ = 1 → |(⟪p + a • q, M (p + a • q)⟫_ℂ).re - (⟪m (p + a • q), M (m (p + a • q))⟫_ℂ).re| ≤ K) :
    ‖⟪p, M q⟫_ℂ - ⟪m p, M (m q)⟫_ℂ‖ ≤ K / 2 := by
  set k : Q → Q → ℂ := fun x y => ⟪x, M y⟫_ℂ - ⟪m x, M (m y)⟫_ℂ with hk
  have ksymm : ∀ x y, k y x = conj (k x y) := fun x y => by
    simp only [hk]
    rw [map_sub, inner_conj_symm, inner_conj_symm, sM, sM]
  show ‖k p q‖ ≤ K / 2
  obtain ⟨a, ha, e⟩ : ∃ a : ℂ, ‖a‖ = 1 ∧ a * k p q = (‖k p q‖ : ℂ) := by
    by_cases h0 : k p q = 0
    · exact ⟨1, norm_one, by rw [h0]; simp⟩
    · have hn : (‖k p q‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      refine ⟨conj (k p q) / ‖k p q‖, ?_, ?_⟩
      · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h0)]
      · rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]; ring
  have bil : ∀ b : ℂ, k (p + b • q) (p + b • q) = k p p + b * k p q + conj b * k q p + conj b * b * k q q := fun b => by
    simp only [hk, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    ring
  have key : 4 * ‖k p q‖ = (k (p + a • q) (p + a • q)).re - (k (p + (-a) • q) (p + (-a) • q)).re := by
    have e2 : conj a * k q p = (‖k p q‖ : ℂ) := by rw [ksymm p q, ← map_mul, e, Complex.conj_ofReal]
    have e3 : k (p + a • q) (p + a • q) - k (p + (-a) • q) (p + (-a) • q) = ((4 * ‖k p q‖ : ℝ) : ℂ) := by
      rw [bil, bil, map_neg]
      push_cast
      linear_combination 2 * e + 2 * e2
    have := congrArg Complex.re e3
    rw [Complex.sub_re, Complex.ofReal_re] at this
    exact this.symm
  have b1 := abs_le.1 (h a ha)
  have b2 := abs_le.1 (h (-a) (by rw [norm_neg, ha]))
  simp only [hk, Complex.sub_re] at key
  linarith [b1.2, b2.1]

variable (L) in
/-- **The heat that one insertion exchanges with a state is bounded uniformly in the number of points.** The states are `x = e^{−iΦ} P + a S`, `|a| = 1`, where `S` is a state made by insertions,
carried to the time `r`, and `P` is the same with one more insertion at the time `τ`; `x'` is `e^{iΦ} x`. -/
def UniformExchange : Prop := ∀ (i : ι) (w : List (Insertion L)) (v : ℕ) (h : Test L) (τ : ℝ), ∃ δ K : ℝ, 0 < δ ∧ ∀ᶠ n in atTop, ∀ r, |r - τ| ≤ δ →
  ∀ (a : ℂ) (x x' : QN (n + 1)), ‖a‖ = 1 → embN (n + 1) x = (phaseU (smear L (A τ) n v h)).symm (V n r 0 (latU n A (V n) (τ, v, h) (act n A (V n) (ω n i) w))) +
      a • V n r 0 (act n A (V n) (ω n i) w) →
    embN (n + 1) x' = phaseU (smear L (A τ) n v h) (embN (n + 1) x) → |rate L g c n r| * |enN T n (eps g n r) x' - enN T n (eps g n r) x| ≤ K

variable {g c V ω} {B : ℕ → ℕ → Obs} (hd : ∀ n, ∃ ε' : ℝ → ℝ, (∀ τ, HasDerivAt (eps g n) (ε' τ) τ) ∧ Continuous ε') (hr : ∀ n, Continuous (rate L g c n))
  (hV : ∀ n, IsLatticeFlow T L g c n (V n)) (hB : ∀ n v, ∃ C, Slope C (B n v)) (hω : ∀ n i, ∃ q, embN (n + 1) q = ω n i)
include hd hr hV hB hω

/-- The states made by insertions are in the form domain. -/
theorem act_form (n : ℕ) (i : ι) (w : List (Insertion L)) : ∃ q, embN (n + 1) q = act n (fun _ => B) (V n) (ω n i) w := by
  obtain ⟨ε', h1, h2⟩ := hd n
  induction w with
  | nil => exact hω n i
  | cons b w ih =>
    obtain ⟨τ, v, h⟩ := b
    obtain ⟨q, hq⟩ := ih
    obtain ⟨C, hC⟩ := hB n v
    obtain ⟨m, -, hm, -, -⟩ := phase_form T hC (wgt L n h) (smear L B n v h) fun z => smear_apply L B n v h z
    obtain ⟨p, hp⟩ := exists_path T h1 h2 (hV n) (hr n) 0 q
    obtain ⟨p', hp'⟩ := exists_path T h1 h2 (hV n) (hr n) τ (m (p τ))
    exact ⟨p' 0, by rw [hp', hm, hp, hq]; rfl⟩

/-- **`UniformSpeed` from the heat that one insertion exchanges.** -/
theorem uniformSpeed_of_exchange (H : UniformExchange T L g c (fun _ => B) V ω) : UniformSpeed L g c (fun _ => B) V ω := by
  intro i w v h τ
  obtain ⟨δ, K, hδ, h1⟩ := H i w v h τ
  refine ⟨δ, K / 2, hδ, ?_⟩
  filter_upwards [h1] with n hn r hrτ
  obtain ⟨ε', d1, d2⟩ := hd n
  obtain ⟨q₀, hq₀⟩ := act_form T hd hr hV hB hω n i w
  obtain ⟨p₀, hp₀⟩ := act_form T hd hr hV hB hω n i ((τ, v, h) :: w)
  obtain ⟨qq, hqq⟩ := exists_path T d1 d2 (hV n) (hr n) 0 q₀
  obtain ⟨pp, hpp⟩ := exists_path T d1 d2 (hV n) (hr n) 0 p₀
  obtain ⟨C, hC⟩ := hB n v
  obtain ⟨m, m', hm, hm', -⟩ := phase_form T hC (wgt L n h) (smear L B n v h) fun z => smear_apply L B n v h z
  set U := phaseU (smear L B n v h) with hU
  set p := pp r
  set q := qq r
  have ep : embN (n + 1) p = V n r 0 (latU n (fun _ => B) (V n) (τ, v, h) (act n (fun _ => B) (V n) (ω n i) w)) := by rw [hpp, hp₀]; rfl
  have eq : embN (n + 1) q = V n r 0 (act n (fun _ => B) (V n) (ω n i) w) := by rw [hqq, hq₀]
  refine ⟨p, q, m' p, m q, ep, eq, hm' p, hm q, ?_⟩
  have hmm : m (m' p) = p := embN_injective (by rw [hm, hm', LinearIsometryEquiv.apply_symm_apply])
  set M := formM (n + 1) (eps g n r) with hM
  have sM : ∀ x y, ⟪M x, y⟫_ℂ = ⟪x, M y⟫_ℂ := symm_of_one_le (one_le_formM (n + 1) (eps_nonneg g n r))
  have goal_eq : ⟪m' p, M q⟫_ℂ - ⟪p, M (m q)⟫_ℂ = ⟪m' p, M q⟫_ℂ - ⟪m (m' p), M (m q)⟫_ℂ := by rw [hmm]
  rw [goal_eq]
  -- the heat exchanged is the diagonal
  have kdiag : ∀ x, (⟪x, M x⟫_ℂ).re - (⟪m x, M (m x)⟫_ℂ).re = enN T n (eps g n r) x - enN T n (eps g n r) (m x) := fun x => by
    have : ‖embN (n + 1) (m x)‖ = ‖embN (n + 1) x‖ := by rw [hm, LinearIsometryEquiv.norm_map]
    rw [enN_eq, enN_eq, this]
    ring
  have hb : ∀ b : ℂ, ‖b‖ = 1 → |rate L g c n r| * |(⟪m' p + b • q, M (m' p + b • q)⟫_ℂ).re - (⟪m (m' p + b • q), M (m (m' p + b • q))⟫_ℂ).re| ≤ K := fun b hb => by
    rw [kdiag, abs_sub_comm]
    exact hn r hrτ b (m' p + b • q) (m (m' p + b • q)) hb (by rw [map_add, map_smul, hm', ep, eq]) (hm _)
  rcases (abs_nonneg (rate L g c n r)).eq_or_lt with h0 | h0
  · have := hb 1 norm_one
    rw [← h0, zero_mul] at this ⊢
    linarith
  · have k1 := polar_exchange (m := m) sM (m' p) q (K := K / |rate L g c n r|) fun b hb' => by
      rw [le_div_iff₀ h0, mul_comm]; exact hb b hb'
    refine (mul_le_mul_of_nonneg_left k1 h0.le).trans (le_of_eq ?_)
    field_simp

/-- **`UniformTimes` from the heat that one insertion exchanges.** -/
theorem uniformTimes_of_exchange (hω1 : ∀ n i, ‖ω n i‖ ≤ 1) (H : UniformExchange T L g c (fun _ => B) V ω) : UniformTimes L (fun _ => B) V ω :=
  uniformTimes_of_speed T hd hr hV hω1 hB (uniformSpeed_of_exchange T hd hr hV hB hω H)

end exchange

/-! ## 2. The flips of the reference state in the limit -/

section flips

variable (g : ℕ → ℝ → ℝ) (V : ∀ n, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)) (r : ℕ → ℕ)

/-- The probability that the lowest state of the time `0` has flipped at the time `τ` stays away from `1`, uniformly in the number of points. Not proved. -/
def UniformFlips : Prop := ∀ τ : ℝ, ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, flipProb T n (eps_nonneg g n τ) (V n τ 0 (vac T (n + 1) (eps_nonneg g n 0))) ≤ 1 - η

variable {T g V r} {A : ℝ → ℕ → ℕ → Obs} {θ : ℕ → ℝ → ℝ} {Q : GowdyField L} {Ω : ∀ τ, Q.H τ}

/-- **The flips of the lattices converge to those of the evolution of the field.** -/
theorem flip_limit (H : EvolutionClause T g A V r θ Q Ω) (τ : ℝ) :
    Tendsto (fun n => flipProb T (r n) (eps_nonneg g (r n) τ) (V (r n) τ 0 (vac T (r n + 1) (eps_nonneg g (r n) 0)))) atTop
      (𝓝 (1 - ‖⟪Ω τ, Q.U τ 0 (Ω 0)⟫_ℂ‖ ^ 2)) := by
  have h1 := (((H.matrix τ 0 [] []).norm).pow 2).const_sub 1
  refine h1.congr fun n => ?_
  show 1 - ‖⟪latRef T g θ (r n) τ, V (r n) τ 0 (latRef T g θ (r n) 0)⟫_ℂ‖ ^ 2 = _
  rw [latRef, latRef, map_smul, inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj, norm_phase, norm_phase, one_mul, one_mul, flipProb]

/-- Under `UniformFlips` the evolved reference state is not orthogonal to the reference state of the later time. -/
theorem reference_overlap_pos (hr : StrictMono r) (H : EvolutionClause T g A V r θ Q Ω) (HF : UniformFlips T g V) (τ : ℝ) : 0 < ‖⟪Ω τ, Q.U τ 0 (Ω 0)⟫_ℂ‖ := by
  obtain ⟨η, h0, h1⟩ := HF τ
  have h2 := le_of_tendsto (flip_limit H τ) (hr.tendsto_atTop.eventually h1)
  by_contra hc
  have h3 : ‖⟪Ω τ, Q.U τ 0 (Ω 0)⟫_ℂ‖ = 0 := le_antisymm (not_lt.1 hc) (norm_nonneg _)
  rw [h3] at h2
  norm_num at h2
  linarith

end flips

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.uniformSpeed_of_exchange
#print axioms RH.GravityLaw.RootIILimit.uniformTimes_of_exchange
#print axioms RH.GravityLaw.RootIILimit.flip_limit
#print axioms RH.GravityLaw.RootIILimit.reference_overlap_pos
