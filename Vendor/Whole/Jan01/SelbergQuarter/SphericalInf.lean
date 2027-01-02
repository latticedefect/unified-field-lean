import Vendor.Whole.Jan01.CuspBridge.Component
import Vendor.Whole.Jan01.OpenAILanglands.Defs2

/-!
# Selberg's ¼, part Q3: the spherical component from the mean value identity

Tom, 2027-01-01: "Do Selberg's ¼". Plan: `dag/plans/2027-01-01_selberg_quarter_plan.md`, part Q3.

Setting: OpenAI's `HilbRep` `σ` of a topological group `G`, unitary; a compact subgroup `K` with a probability measure `μK`;
a nonzero `K`-fixed `x`; and `ω : G → ℂ` with the mean value identity `MeanValue`: `∫_K σ(k g) x dk = ω(g) x` for every `g`.

* §1 `coeff_eq`: `⟪x, σ(g)x⟫ = ω(g)‖x‖²` (Mathlib's convention, conjugate-linear on the left). `omega_continuous`,
  `omega_biInv`: `ω` is continuous and bi-`K`-invariant. `proj_eq`: the projection of `σ(g)x` on the `K`-fixed vectors is
  `ω(g)x`. `cyc_irred_of_mean`: the closed span `cycRep σ x` of `σ(G)x` is irreducible in OpenAI's sense, and
  `cyc_fixed_of_mean`: its `K`-fixed vectors are `ℂx`. Only a probability measure on `K` is used, no invariance.
* §2 `integrableOn_omega`: for `τ` unitary, `u ≠ 0` `K`-fixed with every `K`-fixed vector on `ℂu`, `⟪u, τ(g)u⟫ = ω(g)‖u‖²`,
  a measure `μ` on `G` preserved by left and right translation by `K`, and `Sh` with `k Sh k' = Sh`: if `|⟪a, τ(g)b⟫|^p` is
  integrable on `Sh` for `a, b` in a dense set, `p ≥ 1`, then so is `|ω|^p`. Route: `a, b` near `u` average (`avg`, left
  invariant `μK`) to `c₁u`, `c₂u`, `c₁c₂ ≠ 0` (`avg_eq_smul`); `double_avg`: the `K × K`-average of `⟪a, τ(k⁻¹gk')b⟫` is
  `c̄₁c₂ ω(g)‖u‖²`; Jensen (`enorm_integral_rpow_le`), Tonelli and the change of variables `g ↦ k⁻¹gk'` on `Sh`.
  Here `G` is second countable and Borel.
* §3 `haar_mul_right_of_compact`: a left Haar measure on a locally compact second-countable group is right-invariant under a
  compact subgroup (the modular character is `1` on it: `B = U K`, `B k⁻¹ = B`). So `integrableOn_omega_haar` needs only a
  Haar `μ`; no unimodularity of `GL₂(ℝ)` is used.
* §4 `locRep'`: `CuspBridge/Component.lean` §3 (`locRep`, `continuous_single`) at every place `v : Place F`, the infinite
  ones included.
* §5 `component_of_mean`: for `A.Sound`, a unitary global `π`, any place `v`, a compact `H ≤ GL_n(F_v)` with a probability
  measure, a nonzero `x` fixed by `A.single v H` and the identity for `g ↦ π(A.single v g)`: `A.Component π v σ` with
  `σ = cycRep (locRep' A hA v π) x`, embedded by the inclusion. `component_of_mean_K`: `H = A.K v`. `component_coeff`: the
  coefficient `ω(g)‖x‖²` lies in OpenAI's `σ.diagonal`.
* §6 `component_integrableOn_omega`, and `shell_omega`: OpenAI's `ShellEstimate` for this `σ`, with `|det k| = 1` on `H`,
  gives `|ω|^p` integrable on OpenAI's shell `{g : |det g| ∈ (|z|^n, 1]}` for every `p > 2` and every Haar measure.

**`A.K v` at an infinite place** (`Atlas.Sound.archK`): the `k` with `‖x k‖ = ‖x‖` for the Euclidean norm on `(F_v)^n`, i.e.
`O(n)` at a real place and `U(n)` at a complex one. A Maass form is `SO(2)`-invariant, not `O(2)`-invariant unless it is
even or odd. Nothing here needs `H = A.K v`: `Component` does not mention `K`, so §5 is applied with `H = SO(2)`.

Reuses `CuspBridge`: `subRep`, `subRep_unitary`, `cyc`, `cycRep`, `self_mem_cyc`, `cyc_fixed`, `cyclic_irred`,
`eq_of_project`, and `Spherical.fixedSub`, `rho_mul_apply`, `inner_map`, `inner_adj`. No `sorry`, no `axiom`.
-/

set_option autoImplicit false

noncomputable section

open OAI.NumberTheory.Langlands OAI.NumberTheory.Langlands.Challenges
open MeasureTheory
open scoped InnerProductSpace ComplexConjugate RestrictedProduct Pointwise

namespace RH.SelbergQuarter

open RH.CuspBridge RH.CuspBridge.Spherical

/-! ## 1. The mean value identity gives the spherical coefficient and the Hecke eigen-condition -/

section mean

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  (σ : HilbRep G) (K : Subgroup G) (μK : Measure K)

/-- The mean value identity: `∫_K σ(k g) x dk = ω(g) x`. -/
def MeanValue (x : σ) (ω : G → ℂ) : Prop :=
  ∀ g : G, ∫ k : K, σ.ρ ((k : G) * g) x ∂μK = ω g • x

variable {σ K μK}

theorem integrable_orbit [OpensMeasurableSpace G] [IsFiniteMeasure μK] (hK : IsCompact (K : Set G))
    (f : G → G) (hf : Continuous f) (y : σ) : Integrable (fun k : K => σ.ρ (f k) y) μK := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  exact ((σ.continuous_ρ y).comp (hf.comp continuous_subtype_val)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [MeasurableSpace G] in
/-- A fixed vector does not see a translate by `K` on the other side. -/
theorem inner_fixed_rho (hU : σ.Unitary) {y : σ} (hy : y ∈ fixedSub K σ) {k : G} (hk : k ∈ K) (z : σ) :
    ⟪y, σ.ρ k z⟫_ℂ = ⟪y, z⟫_ℂ := by
  conv_lhs => rw [← hy k hk]
  exact inner_map σ hU k y z

variable [ContinuousMul G] [OpensMeasurableSpace G] [IsProbabilityMeasure μK]

/-- **The mean value identity pins the fixed-vector part of each translate:** `⟪y, σ(g)x⟫ = ω(g)⟪y, x⟫` for `K`-fixed `y`. -/
theorem inner_fixed_mean (hU : σ.Unitary) (hK : IsCompact (K : Set G)) {x : σ} {ω : G → ℂ}
    (hmv : MeanValue σ K μK x ω) {y : σ} (hy : y ∈ fixedSub K σ) (g : G) :
    ⟪y, σ.ρ g x⟫_ℂ = ω g * ⟪y, x⟫_ℂ := by
  have hint := integrable_orbit (μK := μK) hK (fun k => k * g) (continuous_mul_right g) x
  have h1 : ⟪y, ω g • x⟫_ℂ = ∫ k : K, ⟪y, σ.ρ ((k : G) * g) x⟫_ℂ ∂μK := by
    rw [← hmv g, integral_inner hint]
  have h2 : ∀ k : K, ⟪y, σ.ρ ((k : G) * g) x⟫_ℂ = ⟪y, σ.ρ g x⟫_ℂ := fun k => by
    rw [rho_mul_apply]; exact inner_fixed_rho hU hy k.2 _
  simp_rw [h2, integral_const, probReal_univ, one_smul, inner_smul_right] at h1
  exact h1.symm

/-- **Target 1: the diagonal coefficient.** `⟪x, σ(g)x⟫ = ω(g)‖x‖²`. -/
theorem coeff_eq (hU : σ.Unitary) (hK : IsCompact (K : Set G)) {x : σ} (hx : x ∈ fixedSub K σ) {ω : G → ℂ}
    (hmv : MeanValue σ K μK x ω) (g : G) : ⟪x, σ.ρ g x⟫_ℂ = ω g * (‖x‖ : ℂ) ^ 2 := by
  rw [inner_fixed_mean hU hK hmv hx g, inner_self_eq_norm_sq_to_K]; rfl

/-- `ω` is the normalised coefficient. -/
theorem omega_eq (hU : σ.Unitary) (hK : IsCompact (K : Set G)) {x : σ} (hx : x ∈ fixedSub K σ) (hx0 : x ≠ 0)
    {ω : G → ℂ} (hmv : MeanValue σ K μK x ω) (g : G) : ω g = ⟪x, σ.ρ g x⟫_ℂ / (‖x‖ : ℂ) ^ 2 := by
  have : (‖x‖ : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx0))
  rw [coeff_eq hU hK hx hmv g, mul_div_cancel_right₀ _ this]

/-- `ω` is continuous. -/
theorem omega_continuous (hU : σ.Unitary) (hK : IsCompact (K : Set G)) {x : σ} (hx : x ∈ fixedSub K σ)
    (hx0 : x ≠ 0) {ω : G → ℂ} (hmv : MeanValue σ K μK x ω) : Continuous ω := by
  have : ω = fun g => ⟪x, σ.ρ g x⟫_ℂ / (‖x‖ : ℂ) ^ 2 := funext (omega_eq hU hK hx hx0 hmv)
  rw [this]
  exact (continuous_const.inner (σ.continuous_ρ x)).div_const _

/-- `ω` is bi-`K`-invariant. -/
theorem omega_biInv (hU : σ.Unitary) (hK : IsCompact (K : Set G)) {x : σ} (hx : x ∈ fixedSub K σ)
    (hx0 : x ≠ 0) {ω : G → ℂ} (hmv : MeanValue σ K μK x ω) {k k' : G} (hk : k ∈ K) (hk' : k' ∈ K) (g : G) :
    ω (k * g * k') = ω g := by
  rw [omega_eq hU hK hx hx0 hmv, omega_eq hU hK hx hx0 hmv, rho_mul_apply, rho_mul_apply, hx k' hk',
    inner_fixed_rho hU hx hk]

/-- **The Hecke eigen-condition:** the projection of `σ(g)x` on the `K`-fixed vectors is `ω(g)x`. -/
theorem proj_eq (hU : σ.Unitary) (hK : IsCompact (K : Set G)) {x : σ} (hx : x ∈ fixedSub K σ) {ω : G → ℂ}
    (hmv : MeanValue σ K μK x ω) (g : G) : (fixedSub K σ).starProjection (σ.ρ g x) = ω g • x := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ((fixedSub K σ).smul_mem _ hx) fun w hw => ?_
  rw [← inner_conj_symm, inner_sub_right, inner_smul_right, inner_fixed_mean hU hK hmv hw g, sub_self, map_zero]

/-- **Target 2: the closed span of `σ(G)x` is irreducible.** Through `cyclic_irred` (`CuspBridge/Component.lean`), with the
eigen-condition `proj_eq`. -/
theorem cyc_irred_of_mean (hU : σ.Unitary) (hK : IsCompact (K : Set G)) {x : σ} (hx : x ∈ fixedSub K σ)
    (hx0 : x ≠ 0) {ω : G → ℂ} (hmv : MeanValue σ K μK x ω) : (cycRep σ x).Irred :=
  cyclic_irred hU hx hx0 fun g => ⟨ω g, proj_eq hU hK hx hmv g⟩

/-- The `K`-fixed vectors of the closed span are the line `ℂx`. -/
theorem cyc_fixed_of_mean (hU : σ.Unitary) (hK : IsCompact (K : Set G)) {x : σ} (hx : x ∈ fixedSub K σ)
    {ω : G → ℂ} (hmv : MeanValue σ K μK x ω) {y : σ} (hy : y ∈ cyc σ x) (hfix : ∀ k ∈ K, σ.ρ k y = y) :
    ∃ c : ℂ, y = c • x :=
  cyc_fixed (fun g => ⟨ω g, proj_eq hU hK hx hmv g⟩) hy hfix

end mean

/-! ## 2. A dense-set `L^p` estimate passes to the spherical coefficient -/

section lp

theorem enorm_norm_rpow (z : ℂ) {p : ℝ} (hp : 0 ≤ p) : ‖‖z‖ ^ p‖ₑ = ‖z‖ₑ ^ p := by
  rw [Real.enorm_rpow_of_nonneg (norm_nonneg _) hp, enorm_norm]

/-- Jensen for `|·|^p`, `p ≥ 1`, against a probability measure, in `ℝ≥0∞`. -/
theorem enorm_integral_rpow_le {α : Type*} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    {h : α → ℂ} (hh : AEStronglyMeasurable h ν) {p : ℝ} (hp : 1 ≤ p) :
    ‖∫ a, h a ∂ν‖ₑ ^ p ≤ ∫⁻ a, ‖h a‖ₑ ^ p ∂ν := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have h1 : ‖∫ a, h a ∂ν‖ₑ ≤ eLpNorm h 1 ν := by
    rw [eLpNorm_one_eq_lintegral_enorm]; exact enorm_integral_le_lintegral_enorm _
  have h2 : eLpNorm h 1 ν ≤ eLpNorm h (ENNReal.ofReal p) ν :=
    eLpNorm_le_eLpNorm_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hp) hh
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp0.le] at h2
  calc ‖∫ a, h a ∂ν‖ₑ ^ p ≤ ((∫⁻ a, ‖h a‖ₑ ^ p ∂ν) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow (h1.trans h2) hp0.le
    _ = ∫⁻ a, ‖h a‖ₑ ^ p ∂ν := by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] {τ : HilbRep G} {K : Subgroup G} {μK : Measure K} [IsProbabilityMeasure μK]

variable (μK) in
/-- The `K`-average `∫_K τ(k) y dk`. -/
def avg (y : τ) : τ := ∫ k : K, τ.ρ k y ∂μK

theorem avg_fixed [μK.IsMulLeftInvariant] (hK : IsCompact (K : Set G)) (y : τ) {h : G} (hh : h ∈ K) :
    τ.ρ h (avg μK y) = avg μK y := by
  unfold avg
  rw [← (τ.ρ h).integral_comp_comm (integrable_orbit (μK := μK) hK (fun g => g) continuous_id y)]
  simp_rw [← rho_mul_apply]
  exact integral_mul_left_eq_self (μ := μK) (fun k : K => τ.ρ (k : G) y) ⟨h, hh⟩

theorem avg_close (hU : τ.Unitary) (hK : IsCompact (K : Set G)) {u : τ} (hu : ∀ k ∈ K, τ.ρ k u = u) (y : τ) :
    ‖avg μK y - u‖ ≤ ‖y - u‖ := by
  have e : avg μK y - u = ∫ k : K, τ.ρ k (y - u) ∂μK := by
    simp_rw [map_sub]
    rw [integral_sub (integrable_orbit (μK := μK) hK (fun g => g) continuous_id y)
      (integrable_orbit (μK := μK) hK (fun g => g) continuous_id u)]
    have : (fun k : K => τ.ρ (k : G) u) = fun _ => u := funext fun k => hu k k.2
    rw [this, integral_const, probReal_univ, one_smul]; rfl
  rw [e]
  have := norm_integral_le_of_norm_le_const (μ := μK) (f := fun k : K => τ.ρ (k : G) (y - u))
    (C := ‖y - u‖) (Filter.Eventually.of_forall fun k => (hU k _).le)
  simpa using this

/-- **The double average of a coefficient is the coefficient of the averages.** -/
theorem double_avg (hU : τ.Unitary) (hK : IsCompact (K : Set G)) (x₁ y₁ : τ) (g : G) :
    ∫ q : K × K, ⟪x₁, τ.ρ ((q.1 : G)⁻¹ * g * q.2) y₁⟫_ℂ ∂(μK.prod μK) =
      ⟪avg μK x₁, τ.ρ g (avg μK y₁)⟫_ℂ := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  have : OpensMeasurableSpace (K × K) := Prod.opensMeasurableSpace
  have hc : Continuous fun q : K × K => ⟪x₁, τ.ρ ((q.1 : G)⁻¹ * g * q.2) y₁⟫_ℂ :=
    continuous_const.inner ((τ.continuous_ρ y₁).comp
      (((continuous_subtype_val.comp continuous_fst).inv.mul continuous_const).mul
        (continuous_subtype_val.comp continuous_snd)))
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hin : ∀ k : K, ∫ k' : K, ⟪x₁, τ.ρ ((k : G)⁻¹ * g * k') y₁⟫_ℂ ∂μK =
      ⟪τ.ρ k x₁, τ.ρ g (avg μK y₁)⟫_ℂ := by
    intro k
    simp_rw [rho_mul_apply _ ((k : G)⁻¹ * g)]
    rw [integral_inner (integrable_orbit (μK := μK) hK (fun g' => (k : G)⁻¹ * g * g')
        (continuous_const.mul continuous_id) y₁ |>.congr (Filter.Eventually.of_forall fun k' => by
          simp only [rho_mul_apply])), (τ.ρ _).integral_comp_comm
        (integrable_orbit (μK := μK) hK (fun g => g) continuous_id y₁), rho_mul_apply,
      ← inner_adj τ hU, avg]
  simp_rw [hin]
  have hint := integrable_orbit (μK := μK) hK (fun g => g) continuous_id x₁
  rw [← inner_conj_symm]
  unfold avg
  rw [← integral_inner hint, ← integral_conj]
  simp_rw [inner_conj_symm]

/-- A nonzero `K`-fixed `u` with every fixed vector on `ℂu`: a vector close to `u` averages to a nonzero multiple of `u`. -/
theorem avg_eq_smul [μK.IsMulLeftInvariant] (hU : τ.Unitary) (hK : IsCompact (K : Set G)) {u : τ}
    (hu : ∀ k ∈ K, τ.ρ k u = u) (hline : ∀ y : τ, (∀ k ∈ K, τ.ρ k y = y) → ∃ c : ℂ, y = c • u) {y : τ}
    (hy : ‖y - u‖ < ‖u‖) : ∃ c : ℂ, c ≠ 0 ∧ avg μK y = c • u := by
  obtain ⟨c, hc⟩ := hline (avg μK y) fun k hk => avg_fixed hK y hk
  refine ⟨c, fun h0 => ?_, hc⟩
  have h := (avg_close (μK := μK) hU hK hu y).trans_lt hy
  rw [hc, h0, zero_smul, zero_sub, norm_neg] at h
  exact lt_irrefl _ h

/-- **Target 3: a dense-set `L^p` estimate on a `K × K`-invariant set passes to the spherical coefficient.** Let `τ` be
unitary, `u ≠ 0` fixed by the compact `K`, every `K`-fixed vector on `ℂu`, and `⟪u, τ(g)u⟫ = ω(g)‖u‖²`. Let `μ` be a measure
on `G` preserved by left and right translation by `K`, and `Sh` a set with `k Sh k' = Sh` for `k, k' ∈ K`. If
`|⟪x, τ(g)y⟫|^p` is integrable on `Sh` for all `x, y` in a dense `D`, with `p ≥ 1`, then so is `|ω|^p`. -/
theorem integrableOn_omega [μK.IsMulLeftInvariant] (hU : τ.Unitary) (hK : IsCompact (K : Set G)) {u : τ}
    (hu0 : u ≠ 0) (hu : ∀ k ∈ K, τ.ρ k u = u)
    (hline : ∀ y : τ, (∀ k ∈ K, τ.ρ k y = y) → ∃ c : ℂ, y = c • u)
    {ω : G → ℂ} (hcoef : ∀ g, ⟪u, τ.ρ g u⟫_ℂ = ω g * (‖u‖ : ℂ) ^ 2)
    (μ : Measure G) [SFinite μ] (hL : ∀ k ∈ K, MeasurePreserving (fun g => k * g) μ μ)
    (hR : ∀ k ∈ K, MeasurePreserving (fun g => g * k) μ μ)
    (Sh : Set G) (hSh : ∀ k ∈ K, ∀ k' ∈ K, ∀ g, k * g * k' ∈ Sh ↔ g ∈ Sh)
    (D : Set τ) (hD : Dense D) {p : ℝ} (hp : 1 ≤ p)
    (hint : ∀ x ∈ D, ∀ y ∈ D, IntegrableOn (fun g => ‖⟪x, τ.ρ g y⟫_ℂ‖ ^ p) Sh μ) :
    IntegrableOn (fun g => ‖ω g‖ ^ p) Sh μ := by
  have hp0 : 0 < p := lt_of_lt_of_le one_pos hp
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  have hu' : 0 < ‖u‖ := norm_pos_iff.2 hu0
  -- two vectors of `D` near `u`
  have near : ∃ y ∈ D, ‖y - u‖ < ‖u‖ := by
    obtain ⟨y, hy, hyD⟩ := Metric.dense_iff.1 hD u ‖u‖ hu'
    exact ⟨y, hyD, by rw [← dist_eq_norm]; exact hy⟩
  obtain ⟨x₁, hx₁D, hx₁⟩ := id near
  obtain ⟨y₁, hy₁D, hy₁⟩ := near
  obtain ⟨c₁, hc₁, e₁⟩ := avg_eq_smul (μK := μK) hU hK hu hline hx₁
  obtain ⟨c₂, hc₂, e₂⟩ := avg_eq_smul (μK := μK) hU hK hu hline hy₁
  set ν : Measure (K × K) := μK.prod μK
  set f : G → ℂ := fun g => ⟪x₁, τ.ρ g y₁⟫_ℂ with hf
  have hfc : Continuous f := continuous_const.inner (τ.continuous_ρ y₁)
  set c : ℂ := conj c₁ * c₂ * (‖u‖ : ℂ) ^ 2 with hc
  have hc0 : c ≠ 0 := mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hc₁) hc₂)
    (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hu'.ne'))
  -- the double average is `c ω`
  have hF : ∀ g, ∫ q : K × K, f ((q.1 : G)⁻¹ * g * q.2) ∂ν = c * ω g := by
    intro g
    rw [hf]
    simp only
    rw [double_avg hU hK x₁ y₁ g, e₁, e₂, inner_smul_left, map_smul, inner_smul_right, hcoef, hc]
    ring
  -- pointwise Jensen
  have hcont : ∀ g, Continuous fun q : K × K => f ((q.1 : G)⁻¹ * g * q.2) := fun g =>
    hfc.comp (((continuous_subtype_val.comp continuous_fst).inv.mul continuous_const).mul
      (continuous_subtype_val.comp continuous_snd))
  have hJ : ∀ g, ‖c * ω g‖ₑ ^ p ≤ ∫⁻ q, ‖f ((q.1 : G)⁻¹ * g * q.2)‖ₑ ^ p ∂ν := fun g => by
    rw [← hF g]
    exact enorm_integral_rpow_le ν (hcont g).aestronglyMeasurable hp
  -- change of variables on `Sh`
  have hcv : ∀ q : K × K, ∫⁻ g in Sh, ‖f ((q.1 : G)⁻¹ * g * q.2)‖ₑ ^ p ∂μ = ∫⁻ g in Sh, ‖f g‖ₑ ^ p ∂μ := by
    intro q
    let T : G ≃ᵐ G := (MeasurableEquiv.mulLeft ((q.1 : G)⁻¹)).trans (MeasurableEquiv.mulRight (q.2 : G))
    have hT : MeasurePreserving T μ μ := (hR _ q.2.2).comp (hL _ (K.inv_mem q.1.2))
    have hpre : T ⁻¹' Sh = Sh := Set.ext fun g => hSh _ (K.inv_mem q.1.2) _ q.2.2 g
    have := hT.setLIntegral_comp_preimage_emb T.measurableEmbedding (fun g => ‖f g‖ₑ ^ p) Sh
    rw [hpre] at this
    exact this
  -- the swap
  have hmeas : Measurable (Function.uncurry fun (g : G) (q : K × K) => ‖f ((q.1 : G)⁻¹ * g * q.2)‖ₑ ^ p) := by
    have : OpensMeasurableSpace (G × K × K) := Prod.opensMeasurableSpace
    refine Continuous.measurable ?_
    exact (ENNReal.continuous_rpow_const).comp (continuous_enorm.comp (hfc.comp
      (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).inv.mul continuous_fst).mul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))))
  have hbound : ∫⁻ g in Sh, ‖c * ω g‖ₑ ^ p ∂μ ≤ ∫⁻ g in Sh, ‖f g‖ₑ ^ p ∂μ := by
    calc ∫⁻ g in Sh, ‖c * ω g‖ₑ ^ p ∂μ
        ≤ ∫⁻ g in Sh, ∫⁻ q, ‖f ((q.1 : G)⁻¹ * g * q.2)‖ₑ ^ p ∂ν ∂μ := lintegral_mono hJ
      _ = ∫⁻ q, ∫⁻ g in Sh, ‖f ((q.1 : G)⁻¹ * g * q.2)‖ₑ ^ p ∂μ ∂ν :=
          lintegral_lintegral_swap hmeas.aemeasurable
      _ = ∫⁻ q, ∫⁻ g in Sh, ‖f g‖ₑ ^ p ∂μ ∂ν := lintegral_congr hcv
      _ = ∫⁻ g in Sh, ‖f g‖ₑ ^ p ∂μ := by rw [lintegral_const, measure_univ, mul_one]
  -- finiteness from the hypothesis
  have hfin : ∫⁻ g in Sh, ‖f g‖ₑ ^ p ∂μ < ⊤ := by
    have := (hint x₁ hx₁D y₁ hy₁D).2
    unfold HasFiniteIntegral at this
    simp_rw [enorm_norm_rpow _ hp0.le] at this
    exact this
  have hωc : Continuous ω := by
    have : ω = fun g => ⟪u, τ.ρ g u⟫_ℂ / (‖u‖ : ℂ) ^ 2 := funext fun g => by
      rw [hcoef, mul_div_cancel_right₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 hu'.ne'))]
    rw [this]
    exact (continuous_const.inner (τ.continuous_ρ u)).div_const _
  refine ⟨((continuous_norm.comp hωc).rpow_const fun _ => Or.inr hp0.le).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  simp_rw [enorm_norm_rpow _ hp0.le]
  have hmul : ∫⁻ g in Sh, ‖c * ω g‖ₑ ^ p ∂μ = ‖c‖ₑ ^ p * ∫⁻ g in Sh, ‖ω g‖ₑ ^ p ∂μ := by
    simp_rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    exact lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le enorm_ne_top)
  have h1 : ‖c‖ₑ ^ p * ∫⁻ g in Sh, ‖ω g‖ₑ ^ p ∂μ < ⊤ := hmul ▸ hbound.trans_lt hfin
  have h2 : ‖c‖ₑ ^ p ≠ 0 := (ENNReal.rpow_pos (enorm_pos.2 hc0) enorm_ne_top).ne'
  rcases ENNReal.mul_lt_top_iff.1 h1 with ⟨_, hb⟩ | ha | hb
  · exact hb
  · exact absurd ha h2
  · rw [hb]; exact ENNReal.zero_lt_top

end lp

/-! ## 3. Haar measure is right-invariant under a compact subgroup -/

section haar

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure]

/-- **A left Haar measure is right-invariant under a compact subgroup.** The modular character is `1` on `K`: with `U` a
compact neighbourhood of `1`, `B = U K` is compact, has nonempty interior, and `B k⁻¹ = B`. -/
theorem haar_mul_right_of_compact {K : Subgroup G} (hK : IsCompact (K : Set G)) {k : G} (hk : k ∈ K) :
    MeasurePreserving (fun g => g * k) μ μ := by
  obtain ⟨U, hUc, hU1⟩ := exists_compact_mem_nhds (1 : G)
  set B : Set G := U * (K : Set G)
  have hBc : IsCompact B := hUc.mul hK
  have hUB : U ⊆ B := fun g hg => ⟨g, hg, 1, K.one_mem, mul_one g⟩
  have hB0 : μ B ≠ 0 := (Measure.measure_pos_of_mem_nhds μ (Filter.mem_of_superset hU1 hUB)).ne'
  have hBt : μ B ≠ ⊤ := hBc.measure_lt_top.ne
  have hpre : (fun g => g * k) ⁻¹' B = B := by
    ext g
    constructor
    · rintro ⟨a, ha, b, hb, e⟩
      simp only at e
      exact ⟨a, ha, b * k⁻¹, K.mul_mem hb (K.inv_mem hk), by simp only; rw [← mul_assoc, e, mul_inv_cancel_right]⟩
    · rintro ⟨a, ha, b, hb, e⟩
      simp only at e
      exact ⟨a, ha, b * k, K.mul_mem hb hk, by simp only; rw [← mul_assoc, e]⟩
  have hmap := Measure.map_right_mul_eq_modularCharacterFun_smul μ k
  have hB : (Measure.map (· * k) μ) B = μ B := by
    rw [show (fun g : G => g * k) = MeasurableEquiv.mulRight k from rfl, MeasurableEquiv.map_apply]
    exact congrArg μ hpre
  rw [hmap, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul] at hB
  have h1 : ((Measure.modularCharacterFun k : NNReal) : ENNReal) = 1 := by
    have := (ENNReal.mul_eq_right hB0 hBt).1 hB
    exact this
  refine ⟨measurable_mul_const k, ?_⟩
  rw [hmap, ENNReal.smul_def] at *
  ext s hs
  rw [Measure.smul_apply, h1, smul_eq_mul, one_mul]

end haar

/-! ## 4. The local action at any place, the infinite ones included

`CuspBridge/Component.lean` §3 builds `locRep` at a finite place; the proofs use nothing about finiteness, so they are restated
here for `v : Place F`. -/

section locsec

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ} (A : Atlas C n) (hA : A.Sound)
  (v : Place F)

include hA in
theorem single_mul' (g h : MGL n (C.K v)) : A.single v (g * h) = A.single v g * A.single v h := by
  refine eq_of_project A hA _ _ fun w => ?_
  rw [map_mul]
  by_cases hw : w = v
  · subst hw
    rw [(hA.single _ _).1, (hA.single _ _).1, (hA.single _ _).1]
  · rw [(hA.single _ _).2 w hw, (hA.single _ _).2 w hw, (hA.single _ _).2 w hw, mul_one]

include hA in
theorem single_one' : A.single v (1 : MGL n (C.K v)) = 1 := by
  refine eq_of_project A hA _ _ fun w => ?_
  rw [map_one]
  by_cases hw : w = v
  · subst hw; exact (hA.single _ _).1
  · exact (hA.single _ _).2 w hw

/-- `A.single v` as a homomorphism, at any place. -/
def singleHom' : MGL n (C.K v) →* MGL n (Adeles C) where
  toFun := A.single v
  map_one' := single_one' A hA v
  map_mul' := single_mul' A hA v

open Classical in
/-- The adèle with `x` at `v` and the `(i, j)` entry of `1` elsewhere. -/
def entryAdele' (i j : Fin n) (x : C.K v) : Adeles C :=
  RestrictedProduct.inclusion _ _ (Filter.le_principal_iff.2 (Set.finite_singleton v).compl_mem_cofinite)
    (⟨Function.update (fun w => (1 : Matrix (Fin n) (Fin n) (C.K w)) i j) v x,
      Filter.eventually_principal.2 fun w hw => by
        rw [Function.update_of_ne (by simpa using hw), Matrix.one_apply]
        split_ifs
        · exact one_mem _
        · exact zero_mem _⟩ :
      Πʳ w, [C.K w, (C.ring w : Set (C.K w))]_[Filter.principal ({v}ᶜ)])

theorem continuous_entryAdele' (i j : Fin n) : Continuous (entryAdele' (C := C) (n := n) v i j) := by
  classical
  refine (RestrictedProduct.continuous_inclusion _).comp ?_
  refine RestrictedProduct.continuous_rng_of_principal.2 ?_
  show Continuous fun x => Function.update (fun w => (1 : Matrix (Fin n) (Fin n) (C.K w)) i j) v x
  exact continuous_const.update _ continuous_id

include hA in
theorem single_entry' (g : MGL n (C.K v)) (i j : Fin n) :
    (A.single v g).val i j = entryAdele' v i j (g.val i j) := by
  classical
  refine RestrictedProduct.ext _ _ fun w => ?_
  have h1 : (A.single v g).val i j w = (Atlas.projectMatrix C w (A.single v g)).val i j := rfl
  have h2 : (entryAdele' v i j (g.val i j)) w =
      Function.update (fun w => (1 : Matrix (Fin n) (Fin n) (C.K w)) i j) v (g.val i j) w := rfl
  rw [h1, h2]
  by_cases hw : w = v
  · subst hw; rw [(hA.single _ _).1, Function.update_self]
  · rw [(hA.single _ _).2 w hw, Function.update_of_ne hw]; rfl

include hA in
/-- **`A.single v` is continuous, at any place.** -/
theorem continuous_single' : Continuous (A.single v : MGL n (C.K v) → MGL n (Adeles C)) := by
  have hval : Continuous fun g : MGL n (C.K v) => (A.single v g).val :=
    continuous_matrix fun i j => by
      simp_rw [single_entry' A hA v]
      exact (continuous_entryAdele' v i j).comp (Units.continuous_val.matrix_elem i j)
  refine Units.continuous_iff.2 ⟨hval, ?_⟩
  have : (fun g : MGL n (C.K v) => ((A.single v g)⁻¹ : MGL n (Adeles C)).val) =
      fun g => (A.single v g⁻¹).val := by
    funext g
    have := map_inv (singleHom' A hA v) g
    exact congrArg Units.val this.symm
  rw [this]
  exact hval.comp continuous_inv

/-- The local representation of `π` at any place `v`: `g ↦ π(A.single v g)`. -/
def locRep' (π : Global C n) : Local C n v where
  V := π.V
  ρ := π.ρ.comp (singleHom' A hA v)
  continuous_ρ x := (π.continuous_ρ x).comp (continuous_single' A hA v)

theorem locRep'_apply (π : Global C n) (g : MGL n (C.K v)) (x : π) :
    (locRep' A hA v π).ρ g x = π.ρ (A.single v g) x := rfl

theorem locRep'_unitary {π : Global C n} (hU : π.Unitary) : (locRep' A hA v π).Unitary :=
  fun g x => hU _ x

end locsec

/-! ## 5. The OpenAI component at any place -/

section comp

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ} (A : Atlas C n) (hA : A.Sound)

/-- **The OpenAI component from the mean value identity, at any place `v`.** For a unitary global `π`, a compact subgroup
`H ≤ GL_n(F_v)` with a probability measure `μH`, a nonzero `x` fixed by `A.single v H`, and
`∫_H π(A.single v (k g)) x dk = ω(g) x` for every `g`: the closed span of the local translates of `x` is a component of `π` at
`v`, embedded by the inclusion. At an infinite place `H` may be `SO(n)` or `A.K v = O(n)`; `Component` does not mention `K`. -/
theorem component_of_mean (π : Global C n) (hU : π.Unitary) (v : Place F)
    [OpensMeasurableSpace (MGL n (C.K v))] (H : Subgroup (MGL n (C.K v))) (hH : IsCompact (H : Set (MGL n (C.K v))))
    (μH : Measure H) [IsProbabilityMeasure μH] (x : π) (hx : ∀ k ∈ H, π.ρ (A.single v k) x = x) (hx0 : x ≠ 0)
    (ω : MGL n (C.K v) → ℂ) (hmv : ∀ g, ∫ k : H, π.ρ (A.single v ((k : MGL n (C.K v)) * g)) x ∂μH = ω g • x) :
    A.Component π v (cycRep (locRep' A hA v π) x) :=
  ⟨subRep_unitary (locRep'_unitary A hA v hU) _ _,
    cyc_irred_of_mean (μK := μH) (locRep'_unitary A hA v hU) hH hx hx0 hmv,
    ⟨(cyc (locRep' A hA v π) x).subtypeₗᵢ, fun _ _ => rfl⟩⟩

/-- The same with `H = A.K v`, compact by `A.Sound`. -/
theorem component_of_mean_K (π : Global C n) (hU : π.Unitary) (v : Place F)
    [OpensMeasurableSpace (MGL n (C.K v))] (μK : Measure (A.K v)) [IsProbabilityMeasure μK] (x : π)
    (hx : ∀ k ∈ A.K v, π.ρ (A.single v k) x = x) (hx0 : x ≠ 0) (ω : MGL n (C.K v) → ℂ)
    (hmv : ∀ g, ∫ k : A.K v, π.ρ (A.single v ((k : MGL n (C.K v)) * g)) x ∂μK = ω g • x) :
    A.Component π v (cycRep (locRep' A hA v π) x) :=
  component_of_mean A hA π hU v (A.K v) (hA.compact v) μK x hx hx0 ω hmv

/-- The component's diagonal coefficient at its spherical vector is `ω(g)‖x‖²`; in OpenAI's `diagonal`. -/
theorem component_coeff (π : Global C n) (hU : π.Unitary) (v : Place F)
    [OpensMeasurableSpace (MGL n (C.K v))] (H : Subgroup (MGL n (C.K v))) (hH : IsCompact (H : Set (MGL n (C.K v))))
    (μH : Measure H) [IsProbabilityMeasure μH] (x : π) (hx : ∀ k ∈ H, π.ρ (A.single v k) x = x)
    (ω : MGL n (C.K v) → ℂ) (hmv : ∀ g, ∫ k : H, π.ρ (A.single v ((k : MGL n (C.K v)) * g)) x ∂μH = ω g • x) :
    (fun g => ω g * (‖x‖ : ℂ) ^ 2) ∈ (cycRep (locRep' A hA v π) x).diagonal :=
  ⟨⟨x, self_mem_cyc (locRep' A hA v π) x⟩, funext fun g =>
    coeff_eq (μK := μH) (σ := locRep' A hA v π) (locRep'_unitary A hA v hU) hH hx hmv g⟩

end comp

/-! ## 6. The `L^p` passage for Haar measures and for the OpenAI component -/

section haarLp

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] {τ : HilbRep G} {K : Subgroup G}

/-- `integrableOn_omega` for a left Haar measure `μ`: the right invariance under `K` is `haar_mul_right_of_compact`. -/
theorem integrableOn_omega_haar (μK : Measure K) [IsProbabilityMeasure μK] [μK.IsMulLeftInvariant]
    (hU : τ.Unitary) (hK : IsCompact (K : Set G)) {u : τ}
    (hu0 : u ≠ 0) (hu : ∀ k ∈ K, τ.ρ k u = u)
    (hline : ∀ y : τ, (∀ k ∈ K, τ.ρ k y = y) → ∃ c : ℂ, y = c • u)
    {ω : G → ℂ} (hcoef : ∀ g, ⟪u, τ.ρ g u⟫_ℂ = ω g * (‖u‖ : ℂ) ^ 2)
    (μ : Measure G) [μ.IsHaarMeasure] (Sh : Set G) (hSh : ∀ k ∈ K, ∀ k' ∈ K, ∀ g, k * g * k' ∈ Sh ↔ g ∈ Sh)
    (D : Set τ) (hD : Dense D) {p : ℝ} (hp : 1 ≤ p)
    (hint : ∀ x ∈ D, ∀ y ∈ D, IntegrableOn (fun g => ‖⟪x, τ.ρ g y⟫_ℂ‖ ^ p) Sh μ) :
    IntegrableOn (fun g => ‖ω g‖ ^ p) Sh μ :=
  integrableOn_omega (μK := μK) hU hK hu0 hu hline hcoef μ (fun k _ => measurePreserving_mul_left μ k)
    (fun _ hk => haar_mul_right_of_compact μ hK hk) Sh hSh D hD hp hint

end haarLp

section compLp

variable {F : Type} [Field F] [NumberField F] {C : Completions F} {n : ℕ} (A : Atlas C n) (hA : A.Sound)

/-- **The `L^p` passage for the component.** With `σ = cycRep (locRep' A hA v π) x` the component of
`component_of_mean`: a dense-set `L^p` bound for `σ` on an `H × H`-invariant set gives `|ω|^p` integrable there. -/
theorem component_integrableOn_omega (π : Global C n) (hU : π.Unitary) (v : Place F)
    [BorelSpace (MGL n (C.K v))] [SecondCountableTopology (MGL n (C.K v))] [LocallyCompactSpace (MGL n (C.K v))]
    (H : Subgroup (MGL n (C.K v))) (hH : IsCompact (H : Set (MGL n (C.K v))))
    (μH : Measure H) [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant]
    (x : π) (hx : ∀ k ∈ H, π.ρ (A.single v k) x = x) (hx0 : x ≠ 0)
    (ω : MGL n (C.K v) → ℂ) (hmv : ∀ g, ∫ k : H, π.ρ (A.single v ((k : MGL n (C.K v)) * g)) x ∂μH = ω g • x)
    (Sh : Set (MGL n (C.K v))) (hSh : ∀ k ∈ H, ∀ k' ∈ H, ∀ g, k * g * k' ∈ Sh ↔ g ∈ Sh)
    (D : Set (cycRep (locRep' A hA v π) x)) (hD : Dense D) {p : ℝ} (hp : 1 ≤ p)
    (μ : Measure (MGL n (C.K v))) [μ.IsHaarMeasure]
    (hint : ∀ a ∈ D, ∀ b ∈ D, IntegrableOn (fun g => ‖⟪a, (cycRep (locRep' A hA v π) x).ρ g b⟫_ℂ‖ ^ p) Sh μ) :
    IntegrableOn (fun g => ‖ω g‖ ^ p) Sh μ := by
  set τ := locRep' A hA v π
  have hτU : τ.Unitary := locRep'_unitary A hA v hU
  let u : cycRep τ x := ⟨x, self_mem_cyc τ x⟩
  refine integrableOn_omega_haar μH (subRep_unitary hτU _ _) hH (u := u)
    (fun h => hx0 (congrArg Subtype.val h)) (fun k hk => Subtype.ext (hx k hk)) ?_ ?_ μ Sh hSh D hD hp hint
  · intro y hy
    obtain ⟨c, hc⟩ := cyc_fixed_of_mean (μK := μH) hτU hH hx hmv y.2
      (fun k hk => congrArg Subtype.val (hy k hk))
    exact ⟨c, Subtype.ext hc⟩
  · intro g
    exact coeff_eq (μK := μH) (σ := τ) hτU hH hx hmv g

/-- **From OpenAI's `ShellEstimate` to the spherical coefficient.** If the component satisfies OpenAI's `ShellEstimate` and
`|det k| = 1` on `H` (true for `O(n)`, `SO(n)`, `U(n)`), then `|ω|^p` is integrable on OpenAI's shell for every `p > 2` and
every Haar measure. -/
theorem shell_omega (π : Global C n) (hU : π.Unitary) (v : Place F)
    [BorelSpace (MGL n (C.K v))] [SecondCountableTopology (MGL n (C.K v))] [LocallyCompactSpace (MGL n (C.K v))]
    (H : Subgroup (MGL n (C.K v))) (hH : IsCompact (H : Set (MGL n (C.K v))))
    (hdet : ∀ k ∈ H, ‖(k : MGL n (C.K v)).val.det‖ = 1)
    (μH : Measure H) [IsProbabilityMeasure μH] [μH.IsMulLeftInvariant]
    (x : π) (hx : ∀ k ∈ H, π.ρ (A.single v k) x = x) (hx0 : x ≠ 0)
    (ω : MGL n (C.K v) → ℂ) (hmv : ∀ g, ∫ k : H, π.ρ (A.single v ((k : MGL n (C.K v)) * g)) x ∂μH = ω g • x)
    (hS : ShellEstimate C v (cycRep (locRep' A hA v π) x)) :
    ∃ z : (C.K v)ˣ, ‖(z : C.K v)‖ < 1 ∧ ∀ p : ℝ, 2 < p → ∀ μ : Measure (MGL n (C.K v)), [μ.IsHaarMeasure] →
      IntegrableOn (fun g => ‖ω g‖ ^ p) {g | ‖g.val.det‖ ∈ Set.Ioc (‖(z : C.K v)‖ ^ n) 1} μ := by
  obtain ⟨z, hz, D, hD, hint⟩ := hS
  refine ⟨z, hz, fun p hp μ _ => ?_⟩
  refine component_integrableOn_omega A hA π hU v H hH μH x hx hx0 ω hmv _ ?_ D hD (by linarith) μ
    (fun a ha b hb => hint a ha b hb p hp μ)
  intro k hk k' hk' g
  simp only [Set.mem_setOf_eq, Units.val_mul, Matrix.det_mul, norm_mul, hdet k hk, hdet k' hk', one_mul, mul_one]

end compLp

end RH.SelbergQuarter

#print axioms RH.SelbergQuarter.coeff_eq
#print axioms RH.SelbergQuarter.omega_continuous
#print axioms RH.SelbergQuarter.omega_biInv
#print axioms RH.SelbergQuarter.proj_eq
#print axioms RH.SelbergQuarter.cyc_irred_of_mean
#print axioms RH.SelbergQuarter.cyc_fixed_of_mean
#print axioms RH.SelbergQuarter.integrableOn_omega
#print axioms RH.SelbergQuarter.haar_mul_right_of_compact
#print axioms RH.SelbergQuarter.integrableOn_omega_haar
#print axioms RH.SelbergQuarter.continuous_single'
#print axioms RH.SelbergQuarter.component_of_mean
#print axioms RH.SelbergQuarter.component_of_mean_K
#print axioms RH.SelbergQuarter.component_coeff
#print axioms RH.SelbergQuarter.component_integrableOn_omega
#print axioms RH.SelbergQuarter.shell_omega
