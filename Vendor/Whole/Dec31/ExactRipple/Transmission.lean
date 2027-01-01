import Vendor.Whole.Dec31.ExactRipple.Light

/-!
# Nothing is lost on the way: no energy escapes later if none has at the start

Tom, 2026-12-31: "no energy escapes because its perfect transmission with light".

`Fw.ripple_light` asks that no energy escapes from the states at the first time (`Tight`). Here the evolution of the lattice is shown to keep that.

* **`tight_later`**: for unit states of bounded energy of the lattices, whatever they follow, or if they follow nothing: if no energy has escaped at the time `σ`, none has at any later time. The bonds and the walls of the table send none of it away.
* **`Fw.transmission`**: so for states that follow a solution the energy of the ripples between any two later times falls as that of light, and nothing else is lost: what is there at `t` is what was there at `s`, redshifted.

**Why.** A state from which no energy has escaped has a slow curve near it with the whole of its energy. The energy of both falls by twice the bonds, and the state has at least the bonds of the curve. So the state cannot keep energy that the curve has not.

**Not here.** That every state begins so: some do not (`escape_exists`), and it stays a condition on the states at one time. Transmission in the sense of a wave that meets a wall and is not reflected is another statement.
-/

set_option autoImplicit false

noncomputable section

namespace RH.GravityLaw.EinsteinLimit

open Set Filter MeasureTheory UpperHalfPlane RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit

open scoped Topology InnerProductSpace

universe u

variable {κ : Type u} {T : WaveSystem κ} {L σ τ : ℝ} {V : ℝ → ∀ n : ℕ, ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} {x : ∀ ħ, HN (ptsN ħ + 1)}

/-- The first law in the units of the classical lattice. -/
theorem totE_deriv (hL : 0 < L) {ħ : ℝ} (hħ : 0 < ħ) {n : ℕ} {W : ℝ → ℝ → HN (n + 1) ≃ₗᵢ[ℂ] HN (n + 1)} (hW : IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n W) {y : HN (n + 1)} (hy : ‖y‖ = 1) {q : ℝ → QN (n + 1)} (hq : ∀ s, embN (n + 1) (q s) = W s 0 y) (s : ℝ) :
    HasDerivAt (fun s => totE L ħ s (q s)) (-2 * bonE L s (W s 0 y)) s := by
  have e1 : ∀ s, totE L ħ s (q s) = ħ * (ħ * (1 : ℝ) * ((n : ℝ) + 1) / (2 * L) * energyN (n + 1) (Real.exp (-2 * s) / (ħ * 1) ^ 2) (q s)) := fun s => by
    rw [totE, gRen_eps n (by simpa using hħ.le), gRen_rate n (by simpa using hħ) hL]; ring
  have a := ((gowdy_first_law T (Z := fun _ _ => 1) (by simpa using hħ) hL hW hy (q := q) hq s).1).const_mul ħ
  rw [show (fun s => totE L ħ s (q s)) = _ from funext e1]
  refine a.congr_deriv ?_
  rw [bonE, dens₀]; field_simp

/-- What a state has beyond a function of the core near it. -/
theorem rest_le (hL : 0 < L) {ħ : ℝ} (hħ : 0 < ħ) (s : ℝ) {n : ℕ} (q : QN (n + 1)) (F : Core (n + 1)) {M c : ℝ} (h1 : ħ ^ 2 * dens₀ L n * ‖hamF (Real.exp (-2 * s) / ħ ^ 2) F‖ ≤ M) (h3 : ‖cv none F - embN (n + 1) q‖ ≤ c) :
    totE L ħ s (q - toQ F) ≤ totE L ħ s q - (kinE L ħ F + potE L s F) + 2 * (c * M) := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ħ ^ 2 * dens₀ L n := ⟨_, rfl⟩
  obtain ⟨ε, hεd⟩ : ∃ ε : ℝ, ε = Real.exp (-2 * s) / ħ ^ 2 := ⟨_, rfl⟩
  have hε : eps (gRen (fun _ _ => 1) ħ) n s = ε := by rw [hεd, gRen_eps n (by simpa using hħ.le), mul_one]
  have hr : ħ * rate L (gRen (fun _ _ => 1) ħ) (cCl ħ) n s = B := by rw [hB, gRen_rate n (by simpa using hħ) hL, dens₀]; ring
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (sq_nonneg _) (dens₀_nonneg hL n)
  have tot : ∀ p : QN (n + 1), totE L ħ s p = B * energyN (n + 1) ε p := fun p => by rw [totE, hr, hε]
  rw [← hB, ← hεd] at h1
  rw [← energy_eq hL hħ, tot, tot, tot, energy_split ε q F]
  have hc0 : 0 ≤ c := (norm_nonneg _).trans h3
  have a4 : -(c * ‖hamF ε F‖) ≤ (⟪embN (n + 1) q - cv none F, hamF ε F⟫_ℂ).re := by
    have b1 := (abs_le.1 ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (embN (n + 1) q - cv none F) (hamF ε F)))).1
    have b2 : ‖embN (n + 1) q - cv none F‖ * ‖hamF ε F‖ ≤ c * ‖hamF ε F‖ := mul_le_mul_of_nonneg_right (by rw [norm_sub_rev]; exact h3) (norm_nonneg _)
    linarith
  have a5 := mul_le_mul_of_nonneg_left a4 hB0
  have a6 := mul_le_mul_of_nonneg_left h1 hc0
  have e1 : B * -(c * ‖hamF ε F‖) = -(c * (B * ‖hamF ε F‖)) := by ring
  rw [e1] at a5
  linarith

set_option maxHeartbeats 1000000 in
/-- **No energy escapes later if none has escaped at the start.** -/
theorem tight_later (hL : 0 < L) (hV : ∀ ħ, 0 < ħ → ∀ n, IsLatticeFlow T L (gRen (fun _ _ => 1) ħ) (cCl ħ) n (V ħ n)) (hx : ∀ ħ, 0 < ħ → ‖x ħ‖ = 1) {q : ∀ ħ, ℝ → QN (ptsN ħ + 1)}
    (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) {E : ℝ} (hE0 : 0 ≤ E) (hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), totE L ħ σ (q ħ σ) ≤ E) (hT : Tight L σ fun ħ => q ħ σ) {t : ℝ} (ht : σ ≤ t) :
    Tight L t fun ħ => q ħ t := by
  intro δ hδ
  obtain ⟨M, hM, hTδ⟩ := hT (δ / 4) (by positivity)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 6 * (t - σ) + 2 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; linarith
  -- the cut
  obtain ⟨c, hc0, hc1, hcδ⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c * (2 * M + D) ≤ δ / 4 := by
    refine ⟨min 1 (δ / (4 * (2 * M + D))), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ δ / (4 * (2 * M + D)) * (2 * M + D) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  have hk : 0 < c ^ 2 := by positivity
  have hsk : √(c ^ 2) = c := Real.sqrt_sq hc0.le
  obtain ⟨Λ, hΛ, hslow⟩ := exists_slow.{u} hE0 hk
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = √(c ^ 2 * Λ) := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ Real.sqrt_nonneg _
  obtain ⟨-, p2, p3⟩ := ptsN_facts
  have hħ0 : Tendsto (fun ħ : ℝ => ħ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ, s = fun ħ => slowS L ħ (ptsN ħ) σ t := ⟨_, rfl⟩
  have hslim : Tendsto s (𝓝[>] 0) (𝓝 0) := by
    rw [hs]; unfold slowS
    simpa using (p2.div_const L).mul_const (Real.exp (-σ) * √(8 * (t - σ)))
  obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ, r = fun ħ => c ^ 2 + 2 * (s ħ + ħ) + ħ * P + 2 * (ħ * ((ptsN ħ : ℝ) + 1) ^ 2 * (Real.exp (-σ) / L)) := ⟨_, rfl⟩
  have hrlim : Tendsto r (𝓝[>] 0) (𝓝 (c ^ 2)) := by
    rw [hr]
    have := (((hslim.add hħ0).const_mul 2).const_add (c ^ 2)).add (hħ0.mul_const P) |>.add ((p2.mul_const (Real.exp (-σ) / L)).const_mul 2)
    simpa using this
  have hfin : Tendsto (fun ħ => δ / 4 + 2 * ((c + ħ) * M) + D * r ħ) (𝓝[>] 0) (𝓝 (δ / 4 + 2 * ((c + 0) * M) + D * c ^ 2)) :=
    ((((hħ0.const_add c).mul_const M).const_mul 2).const_add (δ / 4)).add (hrlim.const_mul D)
  have hlt : δ / 4 + 2 * ((c + 0) * M) + D * c ^ 2 < δ := by
    have a1 : c ^ 2 ≤ c := by nlinarith
    have a2 := mul_le_mul_of_nonneg_left a1 hD0.le
    linarith
  refine ⟨P + 2, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hq, hE, hTδ, p3, hfin.eventually (gt_mem_nhds hlt), hslim.eventually (gt_mem_nhds one_pos), hħ0.eventually (gt_mem_nhds one_pos)] with ħ hħ hq hE hA hn hf hs1 hħ1
  have hħ : 0 < ħ := hħ
  have hflow := hV ħ hħ (ptsN ħ)
  have hyu : ‖embN (ptsN ħ + 1) (q ħ σ)‖ = 1 := by rw [hq, LinearIsometryEquiv.norm_map, hx ħ hħ]
  obtain ⟨μ, hμ, F, F', hS⟩ := hslow T hL hħ hn ht hflow (q ħ σ) hyu.le hE ħ hħ
  have hcomp : ∀ r, V ħ (ptsN ħ) r σ (embN (ptsN ħ + 1) (q ħ σ)) = V ħ (ptsN ħ) r 0 (x ħ) := fun r => by
    rw [hq]; exact congrArg (fun S : HN (ptsN ħ + 1) ≃ₗᵢ[ℂ] HN (ptsN ħ + 1) => S (x ħ)) (hflow.comp 0 σ r)
  have hSs : Slow T L ħ (ptsN ħ) σ t (V ħ (ptsN ħ)) (embN (ptsN ħ + 1) (q ħ σ)) (c ^ 2) μ (s ħ) ħ E F F' := by rw [hs]; exact hS
  have hs0 : 0 ≤ s ħ := by rw [hs]; unfold slowS; positivity
  have mσ : σ ∈ Icc σ t := left_mem_Icc.2 ht
  have mt : t ∈ Icc σ t := right_mem_Icc.2 ht
  have hμ0 : 0 < μ := by linarith [hμ.1]
  -- the two sizes
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℝ, N₀ = √(c ^ 2 / μ) + ħ := ⟨_, rfl⟩
  obtain ⟨S, hSd⟩ : ∃ S : ℝ, S = √(c ^ 2 * μ) + s ħ + ħ := ⟨_, rfl⟩
  have b1 : √(c ^ 2 / μ) ≤ c := by rw [← hsk]; exact Real.sqrt_le_sqrt (by rw [hsk]; exact div_le_self hk.le hμ.1)
  have b2 : √(c ^ 2 * μ) ≤ P := by rw [hP]; exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hμ.2 hk.le)
  have b3 : √(c ^ 2 / μ) * √(c ^ 2 * μ) = c ^ 2 := by
    rw [← Real.sqrt_mul (by positivity), show c ^ 2 / μ * (c ^ 2 * μ) = c ^ 2 * c ^ 2 by field_simp, Real.sqrt_mul_self hk.le]
  have b4 := Real.sqrt_nonneg (c ^ 2 / μ)
  have b5 := Real.sqrt_nonneg (c ^ 2 * μ)
  have hS0 : 0 ≤ S := by rw [hSd]; positivity
  have hN2 : N₀ ≤ 2 := by rw [hN₀]; linarith
  have hN0 : 0 ≤ N₀ := by rw [hN₀]; positivity
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = ħ * ((ptsN ħ : ℝ) + 1) ^ 2 * (Real.exp (-σ) / L) := ⟨_, rfl⟩
  have hz0 : 0 ≤ z := by rw [hz]; positivity
  have hr' : r ħ = c ^ 2 + 2 * (s ħ + ħ) + ħ * P + 2 * z := by rw [hr, hz]
  have hNS : N₀ * (S + z) ≤ r ħ := by
    have e1 : N₀ * (S + z) = √(c ^ 2 / μ) * √(c ^ 2 * μ) + ħ * √(c ^ 2 * μ) + N₀ * (s ħ + ħ) + N₀ * z := by rw [hN₀, hSd]; ring
    have a1 := mul_le_mul_of_nonneg_left b2 hħ.le
    have a2 := mul_le_mul_of_nonneg_right hN2 (show 0 ≤ s ħ + ħ by positivity)
    have a3 := mul_le_mul_of_nonneg_right hN2 hz0
    rw [e1, b3, hr']; linarith
  have hNS' : N₀ * S ≤ r ħ := (mul_le_mul_of_nonneg_left (by linarith) hN0).trans hNS
  have hħS : ħ * S ≤ r ħ := (mul_le_mul_of_nonneg_right (by rw [hN₀]; linarith) hS0).trans hNS'
  -- the state has at least the bonds of the curve, and the energy of both falls by twice the bonds
  choose! d hd1 hd2 using fun r (hr : r ∈ Icc σ t) => hSs.energy_law hL hħ hr
  rw [← hSd] at hd2
  have hqd : ∀ r, HasDerivAt (fun r => totE L ħ r (q ħ r)) (-2 * bonE L r (V ħ (ptsN ħ) r 0 (x ħ))) r := totE_deriv hL hħ hflow (hx ħ hħ) hq
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun r => totE L ħ r (q ħ r) - (kinE L ħ (F r) + potE L r (F r)) := ⟨_, rfl⟩
  have step := sub_le_int (g := g) (g' := fun r => -2 * bonE L r (V ħ (ptsN ħ) r 0 (x ħ)) - d r) (φ := fun _ => 6 * r ħ) ht (fun r hr => by rw [hg]; exact (hqd r).hasDerivWithinAt.sub (hd1 r hr)) continuousOn_const fun p hp => by
    have a1 := (hSs.compare hL hħ hn hs0 hħ.le hp (q := q ħ p) (by rw [hq, hcomp])).2
    rw [hcomp, ← hN₀, ← hSd] at a1
    have a2 := (abs_le.1 (hd2 p hp)).1
    have a3 : ħ * ((ptsN ħ : ℝ) + 1) ^ 2 * Real.exp (-p) / L ≤ z := by
      rw [hz, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Real.exp_le_exp.2 (by linarith [hp.1])) hL.le) (by positivity)
    have a4 := mul_le_mul_of_nonneg_left (show S + ħ * ((ptsN ħ : ℝ) + 1) ^ 2 * Real.exp (-p) / L ≤ S + z by linarith) hN0
    linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at step
  obtain ⟨A, hA1, hA2⟩ := hA
  have near : ∀ p ∈ Icc σ t, ‖cv none (F p) - embN (ptsN ħ + 1) (q ħ p)‖ ≤ N₀ := fun p hp => by
    have := hSs.near p hp
    rw [hcomp, ← hq p, ← hN₀] at this; exact this
  have start := start_gap hL hħ σ (q ħ σ) (F σ) A hA1 hA2 (near σ mσ)
  have hgσ : g σ ≤ δ / 4 + 2 * (N₀ * M) := by rw [hg]; exact start
  have hham : ħ ^ 2 * dens₀ L (ptsN ħ) * ‖hamF (Real.exp (-2 * t) / ħ ^ 2) (F t)‖ ≤ S := by
    have := (hSs.snap hL hħ mt (fun _ => 0) 1 le_rfl).ham
    rw [hSd]; exact this
  refine ⟨F t, hham.trans (by rw [hSd]; linarith), ?_⟩
  have last := rest_le hL hħ t (q ħ t) (F t) hham (near t mt)
  have hgt : g t = totE L ħ t (q ħ t) - (kinE L ħ (F t) + potE L t (F t)) := by rw [hg]
  rw [← hgt] at last
  have c1 : N₀ * M ≤ (c + ħ) * M := mul_le_mul_of_nonneg_right (by rw [hN₀]; linarith) hM
  have c2 : D * r ħ = (t - σ) * (6 * r ħ) + 2 * r ħ := by rw [hD]; ring
  linarith

/-- **The lattice passes the ripples on without loss.** States follow a solution, and no energy has escaped at the first time. Then none has at any time, and between any two times the energy of the ripples changes as that of light. -/
theorem Fw.transmission {wH : ℝ × ℝ → ℍ} {E : ℝ} (h : Fw T L σ τ V wH x E) (hL : 0 < L) {T0 : ℝ} (hZ : IsWave L T0 (cw wH)) (h0 : T0 < σ) {q : ∀ ħ, ℝ → QN (ptsN ħ + 1)}
    (hq : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), ∀ t, embN (ptsN ħ + 1) (q ħ t) = V ħ (ptsN ħ) t 0 (x ħ)) (hT : Tight L σ fun ħ => q ħ σ) {s t : ℝ} (hs : σ ≤ s) (hst : s < t) (ht : t ≤ τ) :
    (Tight L s fun ħ => q ħ s) ∧ (Tight L t fun ħ => q ħ t) ∧ ∀ A : ℝ, Tendsto (fun ħ => exE L ħ (cw wH) s (q ħ s)) (𝓝[>] 0) (𝓝 A) → Tendsto (fun ħ => exE L ħ (cw wH) t (q ħ t)) (𝓝[>] 0) (𝓝 (Real.exp (-(t - s)) * A)) := by
  obtain ⟨E₁, hE₁, htot, -⟩ := follow_prelim T hL h.flow h.path h.unit h.energy h.fields
  have hE : ∀ᶠ ħ in 𝓝[>] (0 : ℝ), totE L ħ σ (q ħ σ) ≤ E₁ := by
    filter_upwards [hq, htot] with ħ h2 h3
    obtain ⟨q', b1, b2⟩ := h3 σ (left_mem_Icc.2 (by linarith))
    have e1 : q ħ σ = q' := embN_injective ((h2 σ).trans b1.symm)
    rw [e1]; exact b2
  have Ts := tight_later hL h.flow h.unit hq hE₁ hE hT hs
  refine ⟨Ts, tight_later hL h.flow h.unit hq hE₁ hE hT (hs.trans hst.le), fun A hA => ?_⟩
  exact (h.mono hs ht).ripple_light_limit hL hst hZ (h0.trans_le hs) hq Ts hA (right_mem_Icc.2 hst.le)

end RH.GravityLaw.EinsteinLimit

#print axioms RH.GravityLaw.EinsteinLimit.tight_later
#print axioms RH.GravityLaw.EinsteinLimit.Fw.transmission
