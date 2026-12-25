import Vendor.Whole.Dec25.SymSqEntire.Shimura.JoinArch
import Vendor.Nov05.Hammer.ResonanceStrip
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The join of Shimura's integral, II: the pieces give `SymSqSeriesEntire`

`join : Join`, the Prop of `Interface.lean` as stated there. So `SymSqEntire`, Root I's open input, follows from the six
pieces alone (`symSqEntire_of_six`).

The argument. `J(u) = ∫_{Γ₀(4)\ℍ} ψ(4z) θ̄(z) E^*(z, u) y^{1/2} dμ`, with `E^*` the continued `ξ(4u) E(z, u)`, is holomorphic on
`Omega` (`FoldedHolomorphy`), and is `C₁ 4^{1−u} Λ(Sym², 2u)` for `Re u > 4` (`folded_value`, `JoinArch.lean`). So
`G(w) = 4^{w/2−1} J(w/2)/C₁` is holomorphic on `V = {Re w > 0} ∖ {½, 1}` and equals `Λ(Sym², w)` for real `w > 8`. `V` is
connected (`isConnected_V`), so `symSqΛ = G` near every point of `V` (`order_nonneg_of_holo`); the zeros of `ξ` other than `0`, `1`
lie in `V` (`xi_zero_mem_V`), so `symSqΛ` has order `≥ 0` there, which is `SymSqEntire` (`symSqEntire_of_order_nonneg`).

**Used by name.** `symSqEntire_of_order_nonneg`, `meromorphic_symSqΛ`, `analyticAt_symSqΛ`, `symSqΛ_scale`,
`xi_ne_zero_of_one_lt` (`Vendor/Whole/Dec25/SymSqEntire/Order.lean`), `series_of_symSqEntire`, `symSqL_congr` (`Series.lean`),
`HeckeWave.symSq_completed` (`Vendor/Whole/Dec22/HartnollAdelic/SymSqCompleted.lean:142`),
`RH.Hammer.ResonanceStrip.denom_ne_zero_of_half_le_re_vendored` (`Vendor/Nov05/Hammer/ResonanceStrip.lean`: `ξ(2s) ≠ 0` for
`Re s ≥ ½`, `2s ≠ 1`), Mathlib's `MeromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected`,
`Set.Countable.isPathConnected_compl_of_one_lt_rank`.
**New.** The connectedness of `V`, the identity theorem on `V`, and the join.
`order_nonneg_of_holo` is general: any `G` holomorphic on `V` and equal to the Euler product on a ray does. What is
arithmetic is in the pieces, which are hypotheses here.
-/

set_option autoImplicit false

namespace RH.GravityLaw.SymSqEntireProof.Shimura

open RH.BilliardBound RH.GravityLaw.WaveRamanujan Complex Filter Topology Set

/-- `{Re w > 0} ∖ {½, 1}`, the image of `Omega` under `w = 2u`. -/
def V : Set ℂ := {w | 0 < w.re ∧ w ≠ 1 / 2 ∧ w ≠ 1}

theorem isOpen_V : IsOpen V :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne.inter isOpen_ne)

theorem isOpen_Omega : IsOpen Omega :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne.inter isOpen_ne)

/-- `V` is connected: it is the image of the plane minus a countable set under `a + ib ↦ e^a + ib`. -/
theorem isConnected_V : IsConnected V := by
  let φ : ℂ → ℂ := fun z => ((Real.exp z.re : ℝ) : ℂ) + (z.im : ℂ) * I
  have hre : ∀ z, (φ z).re = Real.exp z.re := fun z => by simp [φ, -Complex.ofReal_exp]
  have him : ∀ z, (φ z).im = z.im := fun z => by simp [φ]
  have hc : Continuous φ := by fun_prop
  have hinj : Function.Injective φ := fun z w hzw => by
    refine Complex.ext (Real.exp_injective ?_) ?_
    · exact (hre z).symm.trans ((congrArg Complex.re hzw).trans (hre w))
    · exact (him z).symm.trans ((congrArg Complex.im hzw).trans (him w))
  have hS : (φ ⁻¹' ({1 / 2, 1} : Set ℂ)).Countable := (Set.toFinite _).countable.preimage hinj
  have hpc : IsConnected (φ ⁻¹' ({1 / 2, 1} : Set ℂ))ᶜ :=
    (hS.isPathConnected_compl_of_one_lt_rank (by simp)).isConnected
  have himg : φ '' (φ ⁻¹' ({1 / 2, 1} : Set ℂ))ᶜ = V := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [mem_compl_iff, mem_preimage, mem_insert_iff, mem_singleton_iff, not_or] at hz
      exact ⟨by rw [hre]; exact Real.exp_pos _, hz.1, hz.2⟩
    · rintro ⟨h0, h1, h2⟩
      have hw : φ ((Real.log w.re : ℂ) + (w.im : ℂ) * I) = w := by
        refine Complex.ext ?_ ?_
        · rw [hre]; simp [Real.exp_log h0]
        · rw [him]; simp
      refine ⟨_, ?_, hw⟩
      simp only [mem_compl_iff, mem_preimage, mem_insert_iff, mem_singleton_iff, not_or, hw]
      exact ⟨h1, h2⟩
  rw [← himg]
  exact hpc.image φ hc.continuousOn

/-- The zeros of `ξ` other than `0`, `1` lie in `V`, given `ξ(½) ≠ 0`. -/
theorem xi_zero_mem_V (hhalf : completedRiemannZeta (1 / 2) ≠ 0) {ρ : ℂ} (hρ0 : ρ ≠ 0) (hρ1 : ρ ≠ 1)
    (hξ : completedRiemannZeta ρ = 0) : ρ ∈ V := by
  refine ⟨?_, fun h => hhalf (h ▸ hξ), hρ1⟩
  by_contra hre
  have e : 2 * ((1 - ρ) / 2) = 1 - ρ := by ring
  refine RH.Hammer.ResonanceStrip.denom_ne_zero_of_half_le_re_vendored (s := (1 - ρ) / 2) ?_ ?_ ?_
  · have : ((1 - ρ) / 2).re = (1 - ρ.re) / 2 := by simp
    rw [this]; linarith
  · rw [e]; exact fun h => hρ0 (by linear_combination -h)
  · rw [e, completedRiemannZeta_one_sub, hξ]

variable {ψ : ℂ → ℂ} {s : ℂ} {lam : ℕ → ℂ}

/-- A point sequence on the ray `σ > 9` tending to `10` from the right. -/
theorem tendsto_ray_ten :
    Tendsto (fun n : ℕ => (((10 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (10 : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
  · have h0 : Tendsto (fun n : ℕ => (10 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (10 + 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_add 10
    rw [add_zero] at h0
    have h1 := (Complex.continuous_ofReal.tendsto 10).comp h0
    rwa [show (((10 : ℝ) : ℂ)) = 10 by norm_num] at h1
  · show (((10 : ℝ) + 1 / ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 10
    intro he
    have : (10 : ℝ) + 1 / ((n : ℝ) + 1) = 10 := by exact_mod_cast he
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith

/-- **The identity theorem on `V`**: a function holomorphic on `V`, equal to `symSqΛ C₀` at every real `σ > 8`, puts the
order of `symSqΛ C₀` at `≥ 0` at every point of `V`. -/
theorem order_nonneg_of_holo (h : HeckeWave ψ s lam) {C₀ : ℂ} (hC0 : C₀ ≠ 0) {G : ℂ → ℂ} (hGd : DifferentiableOn ℂ G V)
    (hG : ∀ σ : ℝ, 8 < σ → h.symSqΛ C₀ σ = G σ) {x : ℂ} (hx : x ∈ V) :
    0 ≤ meromorphicOrderAt (h.symSqΛ C₀) x := by
  have hGa : ∀ y ∈ V, AnalyticAt ℂ G y := fun y hy => hGd.analyticAt (isOpen_V.mem_nhds hy)
  set H : ℂ → ℂ := fun w => h.symSqΛ C₀ w - G w with hH
  have hHm : MeromorphicOn H V := fun y hy => (meromorphic_symSqΛ h C₀ y).sub (hGa y hy).meromorphicAt
  have h10V : (10 : ℂ) ∈ V := ⟨by norm_num, by norm_num, by norm_num⟩
  have hξ : completedRiemannZeta 10 ≠ 0 := by
    have := xi_ne_zero_of_one_lt (σ := 10) (by norm_num)
    rwa [show (((10 : ℝ) : ℂ)) = 10 by norm_num] at this
  have hHa : AnalyticAt ℂ H 10 := (analyticAt_symSqΛ h hC0 (by norm_num) (by norm_num) hξ).sub (hGa _ h10V)
  have hfreq : ∃ᶠ z in 𝓝[≠] (10 : ℂ), H z = 0 := by
    refine tendsto_ray_ten.frequently (Frequently.of_forall fun n => ?_)
    have hσ : (8 : ℝ) < 10 + 1 / ((n : ℝ) + 1) := by
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    simp only [hH]
    rw [hG _ hσ, sub_self]
  have htop10 : meromorphicOrderAt H 10 = ⊤ :=
    meromorphicOrderAt_eq_top_iff.2
      ((hHa.frequently_zero_iff_eventually_zero.1 hfreq).filter_mono nhdsWithin_le_nhds)
  have htop : meromorphicOrderAt H x = ⊤ := by
    by_contra hne
    exact hHm.meromorphicOrderAt_ne_top_of_isPreconnected isConnected_V.isPreconnected hx h10V hne htop10
  have hev : h.symSqΛ C₀ =ᶠ[𝓝[≠] x] G := by
    filter_upwards [meromorphicOrderAt_eq_top_iff.1 htop] with w hw
    simpa [hH, sub_eq_zero] using hw
  rw [meromorphicOrderAt_congr hev]
  exact (hGa x hx).meromorphicOrderAt_nonneg

/-- **The function Shimura's integral gives**: holomorphic on `V` and equal to the completed Euler product at every real
`σ > 8`. -/
theorem exists_holo_V (h1 : ThetaMultiplier) (h2 : Unfolding) (h2' : FoldedHolomorphy) (h3 : ZeroMode) (h4 : LocalFactors)
    (h5 : EisContinuation) (h : HeckeWave ψ s lam) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G V ∧ ∀ σ : ℝ, 8 < σ →
      G σ = gammaSym (s - 1 / 2) σ * symSqL (fun n => lam n / (√(n : ℝ) : ℂ)) σ := by
  obtain ⟨C₁, b, hC1, hbp, hval⟩ := folded_value h1 h2 h3 h4 h
  obtain ⟨Es, hEd, hEc, hEb, hEv⟩ := h5
  have hJ : DifferentiableOn ℂ (fun u => foldedIntegral ψ (fun z => Es z u)) Omega :=
    h2' ψ s lam h Omega isOpen_Omega Es hEd hEc hEb
  refine ⟨fun w => (4 : ℂ) ^ (w / 2 - 1) * foldedIntegral ψ (fun z => Es z (w / 2)) / C₁, ?_, fun σ hσ => ?_⟩
  · have hmap : MapsTo (fun w : ℂ => w / 2) V Omega := fun w hw =>
      ⟨by have : (w / 2).re = w.re / 2 := by simp
          rw [this]; linarith [hw.1],
        fun h => hw.2.1 (by linear_combination 2 * h), fun h => hw.2.2 (by linear_combination 2 * h)⟩
    have hJ' : DifferentiableOn ℂ (fun w : ℂ => foldedIntegral ψ (fun z => Es z (w / 2))) V :=
      hJ.comp (f := fun w : ℂ => w / 2) (by fun_prop) hmap
    have hp : Differentiable ℂ (fun w : ℂ => (4 : ℂ) ^ (w / 2 - 1)) := fun w =>
      DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by norm_num))
    exact (hp.differentiableOn.mul hJ').div_const C₁
  · have hre : ((σ : ℂ) / 2).re = σ / 2 := by simp
    have hfold : foldedIntegral ψ (fun z => Es z ((σ : ℂ) / 2)) =
        completedRiemannZeta (4 * ((σ : ℂ) / 2)) * foldedIntegral ψ (fun z => eisHalf z ((σ : ℂ) / 2)) :=
      folded_eis_eq ψ fun z hz => hEv z hz _ (by rw [hre]; linarith)
    have h44 : (4 : ℂ) ^ ((σ : ℂ) / 2 - 1) * (4 : ℂ) ^ (1 - (σ : ℂ) / 2) = 1 := by
      rw [← Complex.cpow_add _ _ (by norm_num)]
      simp
    have hb : symSqL (fun n => lam n / (√(n : ℝ) : ℂ)) = symSqL b := symSqL_congr fun p hp => (hbp p hp).symm
    show (4 : ℂ) ^ ((σ : ℂ) / 2 - 1) * foldedIntegral ψ (fun z => Es z ((σ : ℂ) / 2)) / C₁ = _
    rw [hfold, hval _ (by rw [hre]; linarith), hb, show 2 * ((σ : ℂ) / 2) = σ by ring, div_eq_iff hC1]
    linear_combination (C₁ * (gammaSym (s - 1 / 2) σ * symSqL b σ)) * h44

/-- The pieces give `SymSqEntire`. -/
theorem symSqEntire_of_shimura (h1 : ThetaMultiplier) (h2 : Unfolding) (h2' : FoldedHolomorphy) (h3 : ZeroMode)
    (h4 : LocalFactors) (h5 : EisContinuation) : SymSqEntire := by
  refine symSqEntire_of_order_nonneg fun ψ s lam h C₁ hC1 ρ hρ0 hρ1 hξ => ?_
  obtain ⟨C₀, b, hC0, -, -, hbp, -, hσ, -⟩ := h.symSq_completed
  obtain ⟨G, hGd, hG⟩ := exists_holo_V h1 h2 h2' h3 h4 h5 h
  have hb : symSqL (fun n => lam n / (√(n : ℝ) : ℂ)) = symSqL b := symSqL_congr fun p hp => (hbp p hp).symm
  have h0 : 0 ≤ meromorphicOrderAt (h.symSqΛ C₀) ρ :=
    order_nonneg_of_holo h hC0 hGd (fun σ h8 => by rw [hσ σ (by linarith), hG σ h8, hb])
      (xi_zero_mem_V h4.2.2 hρ0 hρ1 hξ)
  have hk : (((‖C₀‖ ^ 2 : ℝ) : ℂ) / ((‖C₁‖ ^ 2 : ℝ) : ℂ)) ≠ 0 :=
    div_ne_zero (by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hC0))
      (by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.2 hC1))
  have he : h.symSqΛ C₁ = (fun _ => ((‖C₀‖ ^ 2 : ℝ) : ℂ) / ((‖C₁‖ ^ 2 : ℝ) : ℂ)) * h.symSqΛ C₀ :=
    funext fun w => symSqΛ_scale h hC0 hC1 w
  rw [he, meromorphicOrderAt_mul_of_ne_zero analyticAt_const hk]
  exact h0

/-- **The join**, exactly as `Interface.lean` states it. -/
theorem join : Join := fun h1 h2 h2' h3 h4 h5 =>
  series_of_symSqEntire (symSqEntire_of_shimura h1 h2 h2' h3 h4 h5)

/-- **`SymSqEntire` from the six pieces alone.** -/
theorem symSqEntire_of_six (h1 : ThetaMultiplier) (h2 : Unfolding ∧ FoldedHolomorphy) (h3 : ZeroMode) (h4 : LocalFactors)
    (h5 : EisFourier) (h6 : EisArith) : SymSqEntire :=
  symSqEntire_of_pieces join h1 h2 h3 h4 h5 h6

end RH.GravityLaw.SymSqEntireProof.Shimura

#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.order_nonneg_of_holo
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.exists_holo_V
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.join
#print axioms RH.GravityLaw.SymSqEntireProof.Shimura.symSqEntire_of_six
