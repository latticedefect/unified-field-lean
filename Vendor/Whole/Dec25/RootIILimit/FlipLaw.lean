import Vendor.Whole.Dec25.RootIILimit.FlipHeat
import Vendor.Whole.Dec25.RootIILimit.Moves

/-!
# The first law of the Gowdy lattice

`E(τ) = rate(τ) · energyN(ε(τ))`: the energy of a state carried by the lattice evolution, in the Hamiltonian of its time. `E₀(τ) = rate(τ) · λ_0(ε(τ))`: the lowest energy.
`Q = E − E₀ = rate · enN`: the heat. `⟨V⟩ = meanV`: the mean of `∑_i d(z_i, z_{i+1})²`.

* **`lattice_first_law`**: for any couplings with `ε` of class `C¹` and a differentiable rate, any state of the form domain and every time,
  `dE/dτ = rate' ⟨h⟩ + rate · ε' ⟨V⟩`, `dE₀/dτ = rate' λ_0 + rate · ε' ⟨V⟩_lowest`, and for a state of norm `1`
  `dQ/dτ = rate' enN + rate · ε' (⟨V⟩ − ⟨V⟩_lowest)`, `Q ≥ 0`. Nothing is assumed: the three functions are proved to be differentiable.
* **`gowdy_first_law`**: for the couplings of the Gowdy metric, `rate = ħZ(n+1)/2L` does not depend on the time and `ε' = −2ε`, so
  `dE/dτ = −2 · rate · ε ⟨V⟩`, `dE₀/dτ = −2 · rate · ε ⟨V⟩_lowest`, `dQ/dτ = −2 · rate · ε (⟨V⟩ − ⟨V⟩_lowest)`. So the formula `dQ/dτ = −2(⟨V⟩ − ⟨V⟩_lowest)` holds with
  `V` read as the coupling energy `rate · ε · ∑ d²`.
* `gowdy_energy_antitone`: the total energy does not increase with `τ`, which runs toward the singularity; read in the direction in which the torus of symmetry
  grows (`τ` decreasing) the work is done on the lattice and the energy does not decrease. The heat has no fixed sign of its derivative here.
* **`flips_at_once`**: for two or more points, the lowest state of any time `σ`, carried by the evolution, has flipped with positive probability, and has positive heat, at
  some time of `(σ, σ + δ)`, for every `δ > 0`. `heat_of_not_followed`: the corollary of `lowest_not_followed` (one time, in either direction).

Used by name: `energy_law` (`FlipForm.lean`), `hasDerivWithinAt_lowest`, `heat_eq_zero_iff`, `off_line` (`FlipHeat.lean`), `latSys`, `weakAt_of_flow`, `exists_coupC`, `Sys.eq_V`,
`Sys.exists_form`, `gRen_data` (`FlowUnique.lean`), `gRen_eps`, `gRen_rate` (`Root/`), `ground_moves`, `lowest_not_followed` (`Moves.lean`). New: the statements above.
The first law holds for any form `h₀ + ε(τ) V` with compact resolvent and a simple lowest level; what is the lattice's own is `ε = e^{−2τ}/(ħZ)²`, the rate, and that the flips
do happen (`ground_moves`: the coupling is not constant).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.RootIILimit

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

variable {κ : Type*} (T : WaveSystem κ) {L : ℝ} {n : ℕ}

/-! ## 1. Any couplings -/

section general

variable {g c : ℕ → ℝ → ℝ} {ε' : ℝ → ℝ} (hd : ∀ τ, HasDerivAt (eps g n) (ε' τ) τ) (hc : Continuous ε')
  {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hV : IsLatticeFlow T L g c n V)
include hd hc hV

/-- The evolution keeps the form domain: a state of the form domain has a path in it. -/
theorem exists_path (hr : Continuous (rate L g c n)) (σ : ℝ) (q₀ : QN (n + 1)) : ∃ q : ℝ → QN (n + 1), ∀ τ, embN (n + 1) (q τ) = V τ σ (embN (n + 1) q₀) := by
  obtain ⟨C, hC⟩ := exists_coupC (n + 1)
  have hVY : ∀ t s, V t s = (latSys T L g c n hd hc hr).V t s := fun t s =>
    (latSys T L g c n hd hc hr).eq_V C hC hV.refl hV.continuous (fun σ x => weakAt_of_flow T hd hc hr hV C hC σ x) t s
  have h : ∀ τ, ∃ q, embN (n + 1) q = V τ σ (embN (n + 1) q₀) := fun τ => by
    obtain ⟨_, _, h1⟩ := (latSys T L g c n hd hc hr).exists_form (max |σ| |τ|)
    obtain ⟨q', h2, -⟩ := h1 σ (abs_le.1 (le_max_left _ _)) τ (abs_le.1 (le_max_right _ _)) q₀
    exact ⟨q', by rw [hVY]; exact h2⟩
  choose q hq using h
  exact ⟨q, hq⟩

/-- **The first law of the lattice.** -/
theorem lattice_first_law {r' : ℝ → ℝ} (hr : ∀ τ, HasDerivAt (rate L g c n) (r' τ) τ) {σ : ℝ} {x : HN (n + 1)} (hx : ‖x‖ = 1) {q : ℝ → QN (n + 1)}
    (hq : ∀ τ, embN (n + 1) (q τ) = V τ σ x) (τ : ℝ) :
    HasDerivAt (fun t => rate L g c n t * energyN (n + 1) (eps g n t) (q t))
      (r' τ * energyN (n + 1) (eps g n τ) (q τ) + rate L g c n τ * (ε' τ * meanV (V τ σ x))) τ ∧
    HasDerivAt (fun t => rate L g c n t * lamN T (n + 1) 0 (eps g n t))
      (r' τ * lamN T (n + 1) 0 (eps g n τ) + rate L g c n τ * (ε' τ * meanV (vac T (n + 1) (eps_nonneg g n τ)))) τ ∧
    HasDerivAt (fun t => rate L g c n t * enN T n (eps g n t) (q t))
      (r' τ * enN T n (eps g n τ) (q τ) + rate L g c n τ * (ε' τ * (meanV (V τ σ x) - meanV (vac T (n + 1) (eps_nonneg g n τ))))) τ ∧
    0 ≤ enN T n (eps g n τ) (q τ) := by
  have cr : Continuous (rate L g c n) := continuous_iff_continuousAt.2 fun t => (hr t).continuousAt
  obtain ⟨C, hC⟩ := exists_coupC (n + 1)
  set Y := latSys T L g c n hd hc cr with hY
  have hVY : ∀ t s, V t s = Y.V t s := fun t s => Y.eq_V C hC hV.refl hV.continuous (fun σ x => weakAt_of_flow T hd hc cr hV C hC σ x) t s
  have nq : ∀ t, ‖embN (n + 1) (q t)‖ = 1 := fun t => by rw [hq, LinearIsometryEquiv.norm_map, hx]
  have h1 : HasDerivAt (fun t => (⟪q t, formM (n + 1) (eps g n t) (q t)⟫_ℂ).re) (ε' τ * meanV (V τ σ x)) τ := by
    have h := energy_law Y C hC (s := σ) (x := x) (p := q) (fun u => by rw [← hVY]; exact hq u) τ
    have e : (⟪q τ, Y.B (q τ)⟫_ℂ).re = meanV (V τ σ x) := by rw [← hq]; exact re_coup _
    rw [e] at h
    exact h
  have h2 : HasDerivAt (fun t => energyN (n + 1) (eps g n t) (q t)) (ε' τ * meanV (V τ σ x)) τ := by
    refine (h1.sub_const 1).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
    beta_reduce
    rw [← re_inner_formM, nq, one_pow]
  have h3 : HasDerivAt (fun t => lamN T (n + 1) 0 (eps g n t)) (ε' τ * meanV (vac T (n + 1) (eps_nonneg g n τ))) τ := by
    have h := (hasDerivWithinAt_lowest T n (eps_nonneg g n τ)).comp_hasDerivAt τ (hd τ) (Eventually.of_forall fun t => eps_nonneg g n t)
    exact h.congr_deriv (mul_comm _ _)
  have h4 : HasDerivAt (fun t => enN T n (eps g n t) (q t)) (ε' τ * (meanV (V τ σ x) - meanV (vac T (n + 1) (eps_nonneg g n τ)))) τ := by
    refine ((h2.sub h3).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)).congr_deriv (by ring)
    show enN T n (eps g n t) (q t) = energyN (n + 1) (eps g n t) (q t) - lamN T (n + 1) 0 (eps g n t)
    rw [enN, nq, one_pow, mul_one]
  exact ⟨(hr τ).mul h2, (hr τ).mul h3, (hr τ).mul h4, enN_nonneg T n (eps_nonneg g n τ) _⟩

end general

/-! ## 2. The couplings of the Gowdy metric -/

section gowdy

variable {Z : ℝ → ℕ → ℝ} {ħ : ℝ} (hn : 0 < ħ * Z ħ n) (hL : 0 < L) {V : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)}
  (hV : IsLatticeFlow T L (gRen Z ħ) (cCl ħ) n V)
include hn

/-- The coupling of neighbouring points falls at the logarithmic rate `−2`. -/
theorem gowdy_eps_deriv (τ : ℝ) : HasDerivAt (eps (gRen Z ħ) n) (-2 * eps (gRen Z ħ) n τ) τ := by
  rw [funext fun τ => gRen_eps n hn.le τ]
  exact ((((hasDerivAt_id τ).const_mul (-2)).exp).div_const _).congr_deriv (by simp; ring)

theorem gowdy_eps_pos (τ : ℝ) : 0 < eps (gRen Z ħ) n τ := by rw [gRen_eps n hn.le]; positivity

theorem gowdy_eps_cont : Continuous fun τ => -2 * eps (gRen Z ħ) n τ :=
  continuous_const.mul (continuous_iff_continuousAt.2 fun τ => (gowdy_eps_deriv hn τ).continuousAt)

include hL in
theorem gowdy_rate_deriv (τ : ℝ) : HasDerivAt (rate L (gRen Z ħ) (cCl ħ) n) 0 τ := by
  rw [funext (gRen_rate n hn hL)]; exact hasDerivAt_const _ _

include hL hV

theorem gowdy_path (σ : ℝ) (q₀ : QN (n + 1)) : ∃ q : ℝ → QN (n + 1), ∀ τ, embN (n + 1) (q τ) = V τ σ (embN (n + 1) q₀) :=
  exists_path T (gowdy_eps_deriv hn) (gowdy_eps_cont hn) hV (gRen_data n hn hL).2.2 σ q₀

/-- **The first law of the Gowdy lattice**: with `ρ = ħZ(n+1)/2L` and `ε = e^{−2τ}/(ħZ)²`, the work is `−2 ρ ε ⟨V⟩`, on the evolved state and on the lowest one, and the heat
changes by the difference. -/
theorem gowdy_first_law {σ : ℝ} {x : HN (n + 1)} (hx : ‖x‖ = 1) {q : ℝ → QN (n + 1)} (hq : ∀ τ, embN (n + 1) (q τ) = V τ σ x) (τ : ℝ) :
    let ρ := ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L)
    let ε := fun t : ℝ => Real.exp (-2 * t) / (ħ * Z ħ n) ^ 2
    HasDerivAt (fun t => ρ * energyN (n + 1) (ε t) (q t)) (-2 * (ρ * ε τ * meanV (V τ σ x))) τ ∧
    HasDerivAt (fun t => ρ * lamN T (n + 1) 0 (ε t)) (-2 * (ρ * ε τ * meanV (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ)))) τ ∧
    HasDerivAt (fun t => ρ * enN T n (ε t) (q t))
      (-2 * (ρ * ε τ * meanV (V τ σ x) - ρ * ε τ * meanV (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ)))) τ ∧ 0 ≤ ρ * enN T n (ε τ) (q τ) := by
  intro ρ ε
  obtain ⟨h1, h2, h3, h4⟩ := lattice_first_law T (gowdy_eps_deriv hn) (gowdy_eps_cont hn) hV (gowdy_rate_deriv hn hL) hx hq τ
  have e1 : rate L (gRen Z ħ) (cCl ħ) n = fun _ => ρ := funext (gRen_rate n hn hL)
  have e2 : ∀ t, eps (gRen Z ħ) n t = ε t := gRen_eps n hn.le
  have hρ : 0 < ρ := by positivity
  generalize meanV (vac T (n + 1) (eps_nonneg (gRen Z ħ) n τ)) = m at h2 h3 ⊢
  simp only [e1, e2] at h1 h2 h3 h4
  exact ⟨h1.congr_deriv (by ring), h2.congr_deriv (by ring), h3.congr_deriv (by ring), mul_nonneg hρ.le h4⟩

/-- **The total energy does not increase with `τ`**, toward the singularity. -/
theorem gowdy_energy_antitone {σ : ℝ} {x : HN (n + 1)} (hx : ‖x‖ = 1) {q : ℝ → QN (n + 1)} (hq : ∀ τ, embN (n + 1) (q τ) = V τ σ x) :
    Antitone fun t => ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * energyN (n + 1) (Real.exp (-2 * t) / (ħ * Z ħ n) ^ 2) (q t) :=
  antitone_of_deriv_nonpos (fun τ => (gowdy_first_law T hn hL hV hx hq τ).1.differentiableAt) fun τ => by
    rw [(gowdy_first_law T hn hL hV hx hq τ).1.deriv]
    have := meanV_nonneg (V τ σ x)
    have : 0 ≤ ħ * Z ħ n * ((n : ℝ) + 1) / (2 * L) * (Real.exp (-2 * τ) / (ħ * Z ħ n) ^ 2) * meanV (V τ σ x) := by positivity
    linarith

omit hn hL in
/-- A state that has not flipped is of lowest energy. -/
theorem ground_of_flip_zero {ε : ℝ} (hε : 0 ≤ ε) {x : HN (n + 1)} (hx : ‖x‖ = 1) (h : flipProb T n hε x = 0) : IsGround T (n + 1) ε x := by
  have h1 := off_line T hε hx
  rw [h] at h1
  have h2 := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
  rw [h2]
  exact (isGround_vac T (n + 1) hε).smul (T := T) _

omit hL in
/-- **The lowest state flips at once**: carried from any time `σ`, it has left the lowest state with positive probability, and has positive heat, at some time as near after
`σ` as one likes. -/
theorem flips_at_once (h2 : 1 ≤ n) (σ : ℝ) {δ : ℝ} (hδ : 0 < δ) {q : ℝ → QN (n + 1)}
    (hq : ∀ τ, embN (n + 1) (q τ) = V τ σ (vac T (n + 1) (eps_nonneg (gRen Z ħ) n σ))) :
    ∃ τ ∈ Ioo σ (σ + δ), 0 < flipProb T n (eps_nonneg (gRen Z ħ) n τ) (V τ σ (vac T (n + 1) (eps_nonneg (gRen Z ħ) n σ))) ∧
      0 < enN T n (eps (gRen Z ħ) n τ) (q τ) := by
  set x := vac T (n + 1) (eps_nonneg (gRen Z ħ) n σ) with hx
  have nx : ‖x‖ = 1 := norm_vac _ _ _
  have nV : ∀ τ, ‖V τ σ x‖ = 1 := fun τ => by rw [LinearIsometryEquiv.norm_map, nx]
  suffices h : ∃ τ ∈ Ioo σ (σ + δ), 0 < flipProb T n (eps_nonneg (gRen Z ħ) n τ) (V τ σ x) by
    obtain ⟨τ, h1, h3⟩ := h
    refine ⟨τ, h1, h3, lt_of_lt_of_le (mul_pos (gapN_pos T n (eps_nonneg (gRen Z ħ) n τ)) h3) ?_⟩
    have := gap_flip_le_heat T (eps_nonneg (gRen Z ħ) n τ) (q := q τ) (by rw [hq]; exact nV τ)
    rwa [hq] at this
  by_contra hcon
  push Not at hcon
  set I := Icc σ (σ + δ / 2) with hI
  have hg : ∀ τ ∈ I, IsGround T (n + 1) (eps (gRen Z ħ) n τ) (V τ σ x) := fun τ hτ => by
    rcases hτ.1.eq_or_lt with rfl | h
    · rw [hV.refl]; exact isGround_vac T (n + 1) (eps_nonneg (gRen Z ħ) n _)
    · exact ground_of_flip_zero T hV (eps_nonneg (gRen Z ħ) n τ) (nV τ)
        (le_antisymm (hcon τ ⟨h, by linarith [hτ.2]⟩) (flipProb_nonneg T _ (nV τ)))
  have hs : σ ∈ I := ⟨le_rfl, by linarith⟩
  have he : σ + δ / 2 ∈ I := ⟨by linarith, le_rfl⟩
  have hconst : V (σ + δ / 2) σ x = x := by
    have hdn : Dense ((ham T (n + 1) le_rfl).domain : Set (HN (n + 1))) := dense_range_res (formE T (n + 1)) (one_le_formM (n + 1) le_rfl)
    have h3 : ∀ f : (ham T (n + 1) le_rfl).domain, ⟪(f : HN (n + 1)), V (σ + δ / 2) σ x⟫_ℂ = ⟪(f : HN (n + 1)), x⟫_ℂ := fun f => by
      have hder : ∀ t ∈ I, HasDerivWithinAt (fun t => ⟪(f : HN (n + 1)), V t σ x⟫_ℂ) 0 I t := fun t ht => by
        obtain ⟨h, h4⟩ := hV.schrodinger σ x f t
        obtain ⟨h5, h6⟩ := (isGround_iff_ham T (n + 1) (eps_nonneg (gRen Z ħ) n t) _).1 (hg t ht)
        have h7 : ⟪ham T (n + 1) (eps_nonneg (gRen Z ħ) n t) ⟨f, h⟩, V t σ x⟫_ℂ =
            ⟪(f : HN (n + 1)), ham T (n + 1) (eps_nonneg (gRen Z ħ) n t) ⟨V t σ x, h5⟩⟫_ℂ :=
          op_formalAdjoint _ _ ⟨(f : HN (n + 1)), h⟩ ⟨V t σ x, h5⟩
        refine (h4.congr_deriv ?_).hasDerivWithinAt
        rw [h7, h6, inner_smul_right, sub_self, mul_zero, mul_zero]
      have h8 := (convex_Icc σ (σ + δ / 2)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hder (fun _ _ => by rw [norm_zero]) hs he
      rw [zero_mul] at h8
      have h9 := sub_eq_zero.1 (norm_le_zero_iff.1 h8)
      beta_reduce at h9
      rw [h9, hV.refl]
      rfl
    exact ext_inner_left ℂ fun y => congrFun (hdn.denseRange_val.equalizer (g := fun y => ⟪y, V (σ + δ / 2) σ x⟫_ℂ) (h := fun y => ⟪y, x⟫_ℂ)
      (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) (funext h3)) y
  have h4 := hg _ he
  rw [hconst] at h4
  have hne : eps (gRen Z ħ) n σ ≠ eps (gRen Z ħ) n (σ + δ / 2) := by
    rw [gRen_eps n hn.le, gRen_eps n hn.le]
    refine fun h => ?_
    rw [div_left_inj' (by positivity)] at h
    have := Real.exp_injective h
    linarith
  have h5 := ground_moves T (by omega) (eps_nonneg (gRen Z ħ) n σ) hne (isGround_vac T (n + 1) (eps_nonneg (gRen Z ħ) n σ)) h4
  rw [← hx] at h5
  rw [h5, norm_zero] at nx
  exact zero_ne_one nx

omit hL in
/-- `lowest_not_followed` read as heat: at some time the evolved lowest state of the time `0` has flipped and has positive heat. -/
theorem heat_of_not_followed (h2 : 1 ≤ n) {q : ℝ → QN (n + 1)}
    (hq : ∀ τ, embN (n + 1) (q τ) = V τ 0 (vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0))) :
    ∃ τ, 0 < flipProb T n (eps_nonneg (gRen Z ħ) n τ) (V τ 0 (vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0))) ∧ 0 < enN T n (eps (gRen Z ħ) n τ) (q τ) := by
  obtain ⟨τ, h⟩ := lowest_not_followed T h2 hn hV
  have h1 : 0 < flipProb T n (eps_nonneg (gRen Z ħ) n τ) (V τ 0 (vac T (n + 1) (eps_nonneg (gRen Z ħ) n 0))) :=
    sub_pos.2 (pow_lt_one₀ (norm_nonneg _) h two_ne_zero)
  refine ⟨τ, h1, lt_of_lt_of_le (mul_pos (gapN_pos T n (eps_nonneg (gRen Z ħ) n τ)) h1) ?_⟩
  have := gap_flip_le_heat T (eps_nonneg (gRen Z ħ) n τ) (q := q τ) (by rw [hq, LinearIsometryEquiv.norm_map, norm_vac])
  rwa [hq] at this

end gowdy

end RH.GravityLaw.RootIILimit

#print axioms RH.GravityLaw.RootIILimit.lattice_first_law
#print axioms RH.GravityLaw.RootIILimit.gowdy_first_law
#print axioms RH.GravityLaw.RootIILimit.gowdy_energy_antitone
#print axioms RH.GravityLaw.RootIILimit.flips_at_once
#print axioms RH.GravityLaw.RootIILimit.heat_of_not_followed
