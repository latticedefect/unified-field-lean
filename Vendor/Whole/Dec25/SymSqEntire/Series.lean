import Vendor.Whole.Dec25.SymSqEntire.Order

/-!
# `SymSqEntire` is the entire continuation of the Euler product `Γ_ℝ(σ)Γ_ℝ(σ+2ν)Γ_ℝ(σ−2ν) L(Sym², σ)`

* `SymSqSeriesEntire`: for every odd Hecke wave with eigenvalues `λ_p`, some entire `G` equals
  `gammaSym (s − ½) σ · symSqL b σ` at every real `σ > 1`, where `b(n) = λ_n/√n` (only `b` at the primes enters
  `symSqL`). This is the form in which Shimura's integral (the wave against `θ̄` and a half-integral weight Eisenstein series
  on `Γ₀(4)`) would deliver the continuation.
* `symSqEntire_iff_series : SymSqEntire ↔ SymSqSeriesEntire`.
* `order_nonneg_of_series`: one entire function equal to the Euler product on the ray `σ > 1` puts the order of
  `symSqΛ C₁` at `≥ 0` at every point of `ℂ` (identity theorem at `2`, then Mathlib's
  `Meromorphic.exists_meromorphicOrderAt_ne_top_iff_forall`).

Used by name: `HeckeWave.symSq_completed` (`Vendor/Whole/Dec22/HartnollAdelic/SymSqCompleted.lean:142`), `symSqL`
(`Vendor/Whole/Dec22/HartnollAdelic/WaveSymSq.lean:36`), `gammaSym` (`SymSqCompleted.lean:28`), `SymSqEntire`
(`Vendor/Whole/Dec24/GravityLaw/WaveRamanujan/SymSq.lean:102`), and from `Order.lean` of this folder
`symSqEntire_of_order_nonneg`, `meromorphic_symSqΛ`, `analyticAt_symSqΛ`, `symSqΛ_scale`, `xi_ne_zero_of_one_lt`.
New: the two directions.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof

open RH.BilliardBound RH.GravityLaw.WaveRamanujan Complex Filter Topology Set

/-- For every odd Hecke wave, the completed Euler product of its symmetric square, `Γ_ℝ(σ)Γ_ℝ(σ+2ν)Γ_ℝ(σ−2ν) L(Sym², σ)`
with `ν = s − ½` and `b(p) = λ_p/√p`, agrees on the ray `σ > 1` with an entire function. -/
def SymSqSeriesEntire : Prop :=
  ∀ (ψ : ℂ → ℂ) (s : ℂ) (lam : ℕ → ℂ), HeckeWave ψ s lam →
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ ∀ σ : ℝ, 1 < σ →
      G σ = gammaSym (s - 1 / 2) σ * symSqL (fun n => lam n / (√(n : ℝ) : ℂ)) σ

/-- `symSqL b` depends only on `b` at the primes. -/
theorem symSqL_congr {b b' : ℕ → ℂ} (hb : ∀ p : ℕ, p.Prime → b p = b' p) : symSqL b = symSqL b' := by
  funext w
  unfold symSqL
  congr 1
  funext p
  rw [hb p p.prop]

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

theorem real_ne_zero_one {σ : ℝ} (hσ : 1 < σ) : (σ : ℂ) ≠ 0 ∧ (σ : ℂ) ≠ 1 :=
  ⟨by exact_mod_cast (by linarith : σ ≠ 0), by exact_mod_cast (by linarith : σ ≠ 1)⟩

/-- A point sequence on the ray `σ > 1` tending to `2` from the right. -/
theorem tendsto_ray_two :
    Tendsto (fun n : ℕ => (((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (2 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have h0 : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (2 + 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_add 2
    rw [add_zero] at h0
    have h1 : Tendsto (fun n : ℕ => (((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (((2 : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.tendsto 2).comp h0
    rwa [show (((2 : ℝ) : ℂ)) = 2 by norm_num] at h1
  · show (((2 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 2
    intro he
    have : (2 : ℝ) + 1 / ((n : ℝ) + 1) = 2 := by exact_mod_cast he
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- **One entire function equal to the Euler product on `σ > 1` gives `symSqΛ C₀` order `≥ 0` everywhere**, for the
`C₀` of `HeckeWave.symSq_completed`. -/
theorem order_nonneg_of_series (h : HeckeWave ψ s lam) {C₀ : ℂ} {b : ℕ → ℂ}
    (hσ : ∀ σ : ℝ, 1 < σ → h.symSqΛ C₀ σ = gammaSym (s - 1 / 2) σ * symSqL b σ) {G : ℂ → ℂ} (hGd : Differentiable ℂ G)
    (hG : ∀ σ : ℝ, 1 < σ → G σ = gammaSym (s - 1 / 2) σ * symSqL b σ) (hC0 : C₀ ≠ 0) (x : ℂ) :
    0 ≤ meromorphicOrderAt (h.symSqΛ C₀) x := by
  set H : ℂ → ℂ := fun w => h.symSqΛ C₀ w - G w with hH
  have hHm : Meromorphic H := fun y => (meromorphic_symSqΛ h C₀ y).sub (hGd.analyticAt y).meromorphicAt
  have h2 : (((2 : ℝ) : ℂ)) = 2 := by norm_num
  have hξ2 : completedRiemannZeta 2 ≠ 0 := by
    have := xi_ne_zero_of_one_lt (σ := 2) (by norm_num); rwa [h2] at this
  have hHa : AnalyticAt ℂ H 2 :=
    (analyticAt_symSqΛ h hC0 (by norm_num) (by norm_num) hξ2).sub (hGd.analyticAt 2)
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ), H z = 0 := by
    refine tendsto_ray_two.frequently (Frequently.of_forall fun n => ?_)
    have hσ1 : (1 : ℝ) < 2 + 1 / ((n : ℝ) + 1) := by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    simp only [hH]
    rw [hσ _ hσ1, hG _ hσ1, sub_self]
  have hev2 : ∀ᶠ z in 𝓝 (2 : ℂ), H z = 0 := hHa.frequently_zero_iff_eventually_zero.1 hfreq
  have htop2 : meromorphicOrderAt H 2 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.2 (hev2.filter_mono nhdsWithin_le_nhds)
  have htop : meromorphicOrderAt H x = ⊤ := by
    by_contra hne
    exact (hHm.exists_meromorphicOrderAt_ne_top_iff_forall.1 ⟨x, hne⟩ 2) htop2
  have hevx : h.symSqΛ C₀ =ᶠ[𝓝[≠] x] G := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 htop] with w hw
    simpa [hH, sub_eq_zero] using hw
  rw [meromorphicOrderAt_congr hevx]
  exact (hGd.analyticAt x).meromorphicOrderAt_nonneg

theorem symSqEntire_of_series (hS : SymSqSeriesEntire) : SymSqEntire := by
  refine symSqEntire_of_order_nonneg fun ψ s lam h C₁ hC1 ρ _ _ _ => ?_
  obtain ⟨C₀, b, hC0, -, -, hbp, -, hσ, -⟩ := h.symSq_completed
  obtain ⟨G, hGd, hG⟩ := hS ψ s lam h
  have hb : symSqL (fun n => lam n / (√(n : ℝ) : ℂ)) = symSqL b := symSqL_congr fun p hp => (hbp p hp).symm
  rw [hb] at hG
  have h0 := order_nonneg_of_series h hσ hGd hG hC0 ρ
  have hk : (((‖C₀‖ ^ 2 : ℝ) : ℂ) / ((‖C₁‖ ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    have h0' : ((‖C₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hC0)
    have h1' : ((‖C₁‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hC1)
    exact div_ne_zero h0' h1'
  have he : h.symSqΛ C₁ = (fun _ => ((‖C₀‖ ^ 2 : ℝ) : ℂ) / ((‖C₁‖ ^ 2 : ℝ) : ℂ)) * h.symSqΛ C₀ :=
    funext fun w => symSqΛ_scale h hC0 hC1 w
  rw [he, meromorphicOrderAt_mul_of_ne_zero analyticAt_const hk]
  exact h0

theorem series_of_symSqEntire (hE : SymSqEntire) : SymSqSeriesEntire := by
  intro ψ s lam h
  obtain ⟨C₀, b, hC0, -, -, hbp, -, hσ, -⟩ := h.symSq_completed
  obtain ⟨G, hGd, hG⟩ := hE ψ s lam h C₀ hC0
  refine ⟨G, hGd, fun σ hσ1 => ?_⟩
  obtain ⟨h0, h1⟩ := real_ne_zero_one hσ1
  rw [hG _ h0 h1 (xi_ne_zero_of_one_lt hσ1), hσ σ hσ1, symSqL_congr fun p hp => (hbp p hp)]

/-- **`SymSqEntire` is exactly the entire continuation of the completed Euler product from the ray `σ > 1`.** -/
theorem symSqEntire_iff_series : SymSqEntire ↔ SymSqSeriesEntire :=
  ⟨series_of_symSqEntire, symSqEntire_of_series⟩

/-- The three forms are one statement. -/
theorem rankinDivisible_iff_series : RankinDivisible ↔ SymSqSeriesEntire :=
  symSqEntire_iff_rankinDivisible.symm.trans symSqEntire_iff_series

end RH.GravityLaw.SymSqEntireProof

#print axioms RH.GravityLaw.SymSqEntireProof.symSqEntire_iff_series
#print axioms RH.GravityLaw.SymSqEntireProof.rankinDivisible_iff_series
#print axioms RH.GravityLaw.SymSqEntireProof.order_nonneg_of_series
