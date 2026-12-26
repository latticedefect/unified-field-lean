import Vendor.Whole.Dec25.HalphenFlow.EveryUniverse

/-!
# A closed universe is a modular one for its whole life

Tom, 2026-12-25: "Whole life", "Extend the modular match from near one moment to a universe's entire life".

`EveryUniverse.lean`: a closed universe with three different sides that moves by the Ricci flow agrees with a modular one near one moment. Here the
agreement is on the whole interval on which the flow is given, and in the flow's own time.

* `match_values`: any three numbers `P > Q > R` at any time are the values of a theta solution moved by a Möbius map.
* **`whole_life`**: let the sides move at any continuous speed `v`, `cᵢ' = v · wallForce c i`, on an open interval `I`, and let `T` be a time with
  `T' = v`. If the sides are different at one moment of `I`, then **at every moment of `I`** they are those of one modular universe, read at the time
  `T`. The same Möbius map serves throughout, and the point `τ` never leaves the imaginary axis (`0 < e T + d`, `a T + b < 0`).
* **`ricci_flow_whole_life`**: so for the Ricci flow `∂_s g = −2 Ric` of the tree's metric on an open interval, with `T' = e^{−2Σc}`.
* **`order_kept`**: the order of the sides never changes, and no two sides become equal, during the life of the universe.

**How it goes.** The moments of `I` where the match holds form an open set, by uniqueness. It is closed in `I`: the theta solution can end only at an
end of the imaginary axis. At `τ → 0` the difference `p − q` of two faces, a multiple of `H₂`, is unbounded; at `τ → i∞` the map of the time has a pole
and `q − r`, a multiple of `H₄/(eT + d)²`, is unbounded. The faces of a universe that is still there are finite.

**Triviality check.** The content is the closedness, which uses the values of the theta functions at both cusps
(`H₂_resToImagAxis_inv`, `tendsto_H₄_resToImagAxis_atTop`).

What is not here: two equal sides, for which `τ` would sit at a cusp all the time; how long the life is, beyond `universe_life`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.HalphenFlow

open SPPort Filter Topology Set
open RH.GravityLaw.BianchiNine (wallForce)
open scoped Real

/-! ## 1. Any three values -/

/-- Any `P > Q > R` at the time `τ₀` are the values of the theta solution moved by a Möbius map of the time. -/
theorem match_values {P Q R : ℝ} (τ₀ : ℝ) (hPQ : Q < P) (hQR : R < Q) :
    ∃ a b e d : ℝ, 0 < a * d - b * e ∧ 0 < e * τ₀ + d ∧ a * τ₀ + b < 0 ∧
      moved th0 a b e d τ₀ = P ∧ moved th1 a b e d τ₀ = Q ∧ moved th2 a b e d τ₀ = R := by
  have hpr : 0 < P - R := by linarith
  obtain ⟨y, hy, hs⟩ := shape_onto (s := (P - Q) / (P - R)) (div_pos (by linarith) hpr) ((div_lt_one hpr).2 (by linarith))
  obtain ⟨h2, h4⟩ := ax_pos hy
  have hpi := Real.pi_pos
  obtain ⟨u, hu⟩ : ∃ u, u = -(2 * π * y) := ⟨_, rfl⟩
  have hu0 : u < 0 := by
    have : 0 < 2 * π * y := by positivity
    linarith
  have huy : -u / (2 * π) = y := by rw [hu]; field_simp
  obtain ⟨k, hk⟩ : ∃ k, k = 8 * (P - Q) / ax H₂ y := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; exact div_pos (by linarith) h2
  obtain ⟨g, hg⟩ : ∃ g, g = R - k * th2 u := ⟨_, rfl⟩
  have ed : (2 * g * u + k) * (1 - 2 * g * τ₀) - (u * (1 - 2 * g * τ₀) - k * τ₀) * (2 * g) = k := by ring
  have e1 : 2 * g * τ₀ + (1 - 2 * g * τ₀) = 1 := by ring
  have eu : (2 * g * u + k) * τ₀ + (u * (1 - 2 * g * τ₀) - k * τ₀) = u := by ring
  have val : ∀ f : ℝ → ℝ, moved f (2 * g * u + k) (u * (1 - 2 * g * τ₀) - k * τ₀) (2 * g) (1 - 2 * g * τ₀) τ₀ = k * f u + g := fun f => by
    unfold moved
    rw [ed, e1, eu]
    ring
  have d01 : th0 u - th1 u = ax H₂ y / 8 := by unfold th0 th1; rw [huy]; ring
  have d12 : th1 u - th2 u = ax H₄ y / 8 := by unfold th1 th2; rw [huy]; ring
  have k1 : k * (ax H₂ y / 8) = P - Q := by rw [hk]; field_simp
  have k2 : k * (ax H₄ y / 8) = Q - R := by
    have hsum : ax H₂ y + ax H₄ y ≠ 0 := by positivity
    have h5 : ax H₂ y * (P - R) = (P - Q) * (ax H₂ y + ax H₄ y) := by
      unfold lam at hs
      rwa [div_eq_div_iff hsum hpr.ne'] at hs
    rw [hk]
    field_simp
    linear_combination -h5
  refine ⟨2 * g * u + k, u * (1 - 2 * g * τ₀) - k * τ₀, 2 * g, 1 - 2 * g * τ₀, by rw [ed]; exact hk0, by rw [e1]; exact one_pos,
    by rw [eu]; exact hu0, ?_, ?_, ?_⟩ <;> rw [val]
  · linear_combination hg + k1 + k2 + k * d01 + k * d12
  · linear_combination hg + k2 + k * d12
  · linear_combination hg

/-! ## 2. Halphen's system at a speed -/

/-- The field at the speed `v`: the three functions together. -/
def Runs (v : ℝ) (F : ℝ → ℝ × ℝ × ℝ) (t : ℝ) : Prop := HasDerivAt F (v • field (F t)) t

/-- The faces of a universe whose sides move at the speed `v` along the force. -/
theorem runs_faces {c : ℝ → Fin 3 → ℝ} {t v : ℝ} (h : ∀ i, HasDerivAt (fun s => c s i) (v * wallForce (c t) i) t) :
    Runs v (fun s => (face (c s) 0, face (c s) 1, face (c s) 2)) t := by
  have hA : ∀ i, HasDerivAt (fun s => Real.exp (2 * c s i)) (Real.exp (2 * c t i) * (2 * (v * wallForce (c t) i))) t := fun i =>
    ((h i).const_mul 2).exp
  have f0 : HasDerivAt (fun s => face (c s) 0) (v * (2 * (face (c t) 1 * face (c t) 2 - face (c t) 0 * face (c t) 1 -
      face (c t) 0 * face (c t) 2))) t := by
    refine ((hA 1).fun_mul (hA 2)).congr_deriv ?_
    rw [RH.GravityLaw.BianchiNine.wallForce_one, RH.GravityLaw.BianchiNine.wallForce_two]
    show _ = v * (2 * (Real.exp (2 * c t 2) * Real.exp (2 * c t 0) * (Real.exp (2 * c t 0) * Real.exp (2 * c t 1)) -
      Real.exp (2 * c t 1) * Real.exp (2 * c t 2) * (Real.exp (2 * c t 2) * Real.exp (2 * c t 0)) -
        Real.exp (2 * c t 1) * Real.exp (2 * c t 2) * (Real.exp (2 * c t 0) * Real.exp (2 * c t 1))))
    ring
  have f1 : HasDerivAt (fun s => face (c s) 1) (v * (2 * (face (c t) 2 * face (c t) 0 - face (c t) 1 * face (c t) 2 -
      face (c t) 1 * face (c t) 0))) t := by
    refine ((hA 2).fun_mul (hA 0)).congr_deriv ?_
    rw [RH.GravityLaw.BianchiNine.wallForce_two, RH.GravityLaw.BianchiNine.wallForce_zero]
    show _ = v * (2 * (Real.exp (2 * c t 0) * Real.exp (2 * c t 1) * (Real.exp (2 * c t 1) * Real.exp (2 * c t 2)) -
      Real.exp (2 * c t 2) * Real.exp (2 * c t 0) * (Real.exp (2 * c t 0) * Real.exp (2 * c t 1)) -
        Real.exp (2 * c t 2) * Real.exp (2 * c t 0) * (Real.exp (2 * c t 1) * Real.exp (2 * c t 2))))
    ring
  have f2 : HasDerivAt (fun s => face (c s) 2) (v * (2 * (face (c t) 0 * face (c t) 1 - face (c t) 2 * face (c t) 0 -
      face (c t) 2 * face (c t) 1))) t := by
    refine ((hA 0).fun_mul (hA 1)).congr_deriv ?_
    rw [RH.GravityLaw.BianchiNine.wallForce_zero, RH.GravityLaw.BianchiNine.wallForce_one]
    show _ = v * (2 * (Real.exp (2 * c t 1) * Real.exp (2 * c t 2) * (Real.exp (2 * c t 2) * Real.exp (2 * c t 0)) -
      Real.exp (2 * c t 0) * Real.exp (2 * c t 1) * (Real.exp (2 * c t 1) * Real.exp (2 * c t 2)) -
        Real.exp (2 * c t 0) * Real.exp (2 * c t 1) * (Real.exp (2 * c t 2) * Real.exp (2 * c t 0))))
    ring
  exact f0.prodMk (f1.prodMk f2)

/-- The three moved theta functions at the time `T`. -/
def movedAll (a b e d τ : ℝ) : ℝ × ℝ × ℝ := (moved th0 a b e d τ, moved th1 a b e d τ, moved th2 a b e d τ)

theorem movedAll_hasDerivAt {a b e d τ : ℝ} (hw : 0 < e * τ + d) (hn : a * τ + b < 0) :
    HasDerivAt (movedAll a b e d) (field (movedAll a b e d τ)) τ :=
  halphen_iff_field (p := moved th0 a b e d) (q := moved th1 a b e d) (r := moved th2 a b e d)
    (mobius_halphen hw.ne' (theta_halphen (div_neg_of_neg_of_pos hn hw)))

/-- Two solutions at the same continuous speed that agree at one time agree near it. -/
theorem runs_unique {F G : ℝ → ℝ × ℝ × ℝ} {v : ℝ → ℝ} {t₀ : ℝ} (hv : ContinuousAt v t₀) (hF : ∀ᶠ t in 𝓝 t₀, Runs (v t) F t)
    (hG : ∀ᶠ t in 𝓝 t₀, Runs (v t) G t) (h0 : F t₀ = G t₀) : F =ᶠ[𝓝 t₀] G := by
  obtain ⟨K, U, hU, hK⟩ := (contDiff_field.contDiffAt (x := F t₀)).exists_lipschitzOnWith
  have m := hF.self_of_nhds.continuousAt.eventually hU
  have m' := hG.self_of_nhds.continuousAt.eventually (h0 ▸ hU)
  have hb : ∀ᶠ t in 𝓝 t₀, ‖v t‖₊ ≤ ‖v t₀‖₊ + 1 := hv.nnnorm.eventually_le_const (lt_add_one _)
  refine ODE_solution_unique_of_eventually (v := fun t x => v t • field x) (s := fun _ => U) (K := (‖v t₀‖₊ + 1) * K)
    (hb.mono fun t ht => ?_) (hF.and m) (hG.and m') h0
  exact ((lipschitzWith_smul (v t)).comp_lipschitzOnWith hK).weaken (mul_le_mul_left ht K)

/-! ## 3. The two ends of the axis -/

theorem moved_sub_01 (a b e d τ : ℝ) : moved th0 a b e d τ - moved th1 a b e d τ =
    (a * d - b * e) / (e * τ + d) ^ 2 * (ax H₂ (-((a * τ + b) / (e * τ + d)) / (2 * π)) / 8) := by
  unfold moved th0 th1; ring

theorem moved_sub_12 (a b e d τ : ℝ) : moved th1 a b e d τ - moved th2 a b e d τ =
    (a * d - b * e) / (e * τ + d) ^ 2 * (ax H₄ (-((a * τ + b) / (e * τ + d)) / (2 * π)) / 8) := by
  unfold moved th1 th2; ring

theorem ax_H₄_atTop : Tendsto (ax H₄) atTop (𝓝 1) := by
  have h : Tendsto (ax H₄) atTop (𝓝 (1 : ℂ).re) := (Complex.continuous_re.tendsto _).comp tendsto_H₄_resToImagAxis_atTop
  rwa [Complex.one_re] at h

/-- `H₂` is unbounded at the end `τ → 0` of the axis. -/
theorem ax_H₂_zero : Tendsto (ax H₂) (𝓝[>] 0) atTop := by
  have h1 : Tendsto (fun y : ℝ => y ^ 2 * ax H₄ y) atTop atTop :=
    Tendsto.atTop_mul_pos one_pos (tendsto_pow_atTop two_ne_zero) ax_H₄_atTop
  have h2 : Tendsto (fun y : ℝ => ax H₂ y⁻¹) atTop atTop := by
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    unfold ax
    rw [H₂_resToImagAxis_inv y hy, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  refine (h2.comp tendsto_inv_nhdsGT_zero).congr fun y => ?_
  simp

/-! ## 4. The whole life -/

/-- **A closed universe is a modular one for its whole life.** The sides move at a continuous speed `v` along the force on an open interval `I`,
`T' = v`, and `c₀ < c₁ < c₂` at one moment `t₀`. Then one theta solution, moved by one Möbius map of the time, gives the sides at every moment of
`I`, and its point stays on the open imaginary axis. -/
theorem whole_life {c : ℝ → Fin 3 → ℝ} {v T : ℝ → ℝ} {I : Set ℝ} {t₀ : ℝ} (hI : IsOpen I) (hI' : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hv : ContinuousOn v I) (hT : ∀ t ∈ I, HasDerivAt T (v t) t)
    (hc : ∀ t ∈ I, ∀ i, HasDerivAt (fun s => c s i) (v t * wallForce (c t) i) t) (h01 : c t₀ 0 < c t₀ 1) (h12 : c t₀ 1 < c t₀ 2) :
    ∃ a b e d : ℝ, 0 < a * d - b * e ∧ ∀ t ∈ I, 0 < e * T t + d ∧ a * T t + b < 0 ∧
      (face (c t) 0, face (c t) 1, face (c t) 2) = movedAll a b e d (T t) ∧
        c t = ofFaces (moved th0 a b e d (T t)) (moved th1 a b e d (T t)) (moved th2 a b e d (T t)) := by
  have hm : ∀ {x y : ℝ}, x < y → Real.exp (2 * x) < Real.exp (2 * y) := fun h => Real.exp_lt_exp.2 (by linarith)
  have p0 : face (c t₀) 1 < face (c t₀) 0 := by
    show Real.exp (2 * c t₀ 2) * Real.exp (2 * c t₀ 0) < Real.exp (2 * c t₀ 1) * Real.exp (2 * c t₀ 2)
    rw [mul_comm]
    exact mul_lt_mul_of_pos_right (hm h01) (Real.exp_pos _)
  have p1 : face (c t₀) 2 < face (c t₀) 1 := by
    show Real.exp (2 * c t₀ 0) * Real.exp (2 * c t₀ 1) < Real.exp (2 * c t₀ 2) * Real.exp (2 * c t₀ 0)
    rw [mul_comm]
    exact mul_lt_mul_of_pos_right (hm h12) (Real.exp_pos _)
  obtain ⟨a, b, e, d, hδ, w0, n0, v0, v1, v2⟩ := match_values (T t₀) p0 p1
  refine ⟨a, b, e, d, hδ, ?_⟩
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ × ℝ × ℝ, F = fun s => (face (c s) 0, face (c s) 1, face (c s) 2) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ → ℝ × ℝ × ℝ, G = fun s => movedAll a b e d (T s) := ⟨_, rfl⟩
  have hF : ∀ t ∈ I, Runs (v t) F t := fun t ht => by rw [hFdef]; exact runs_faces (hc t ht)
  have hG : ∀ t ∈ I, 0 < e * T t + d → a * T t + b < 0 → Runs (v t) G t := fun t ht h1 h2 => by
    rw [hGdef]; exact (movedAll_hasDerivAt h1 h2).scomp t (hT t ht)
  -- the moments where the match holds
  obtain ⟨M, hM⟩ : ∃ M : Set ℝ, M = {t | t ∈ I ∧ 0 < e * T t + d ∧ a * T t + b < 0 ∧ F t = G t} := ⟨_, rfl⟩
  have cw : ∀ t ∈ I, ContinuousAt (fun s => e * T s + d) t := fun t ht => ((hT t ht).continuousAt.const_mul e).add_const d
  have cn : ∀ t ∈ I, ContinuousAt (fun s => a * T s + b) t := fun t ht => ((hT t ht).continuousAt.const_mul a).add_const b
  have hMo : IsOpen M := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    rw [hM] at ht ⊢
    obtain ⟨h1, h2, h3, h4⟩ := ht
    have inI : ∀ᶠ s in 𝓝 t, s ∈ I := hI.mem_nhds h1
    have near : ∀ᶠ s in 𝓝 t, s ∈ I ∧ 0 < e * T s + d ∧ a * T s + b < 0 :=
      inI.and (((cw t h1).eventually_const_lt h2).and ((cn t h1).eventually_lt_const h3))
    have := runs_unique (hv.continuousAt (hI.mem_nhds h1)) (inI.mono hF)
      (near.mono fun s hs => hG s hs.1 hs.2.1 hs.2.2) h4
    filter_upwards [near, this] with s hs hs'
    exact ⟨hs.1, hs.2.1, hs.2.2, hs'⟩
  have hMc : closure M ∩ I ⊆ M := by
    rintro t ⟨htc, ht⟩
    have : (𝓝[M] t).NeBot := mem_closure_iff_nhdsWithin_neBot.1 htc
    have inM : ∀ᶠ s in 𝓝[M] t, s ∈ I ∧ 0 < e * T s + d ∧ a * T s + b < 0 ∧ F s = G s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [hM] at hs; exact hs
    have lw : Tendsto (fun s => e * T s + d) (𝓝[M] t) (𝓝 (e * T t + d)) := (cw t ht).tendsto.mono_left nhdsWithin_le_nhds
    have ln : Tendsto (fun s => a * T s + b) (𝓝[M] t) (𝓝 (a * T t + b)) := (cn t ht).tendsto.mono_left nhdsWithin_le_nhds
    have lF : Tendsto F (𝓝[M] t) (𝓝 (F t)) := (hF t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have w1 : 0 ≤ e * T t + d := ge_of_tendsto lw (inM.mono fun s hs => hs.2.1.le)
    have n1 : a * T t + b ≤ 0 := le_of_tendsto ln (inM.mono fun s hs => hs.2.2.1.le)
    -- the differences of the faces have limits
    have l01 : Tendsto (fun s => (F s).1 - (F s).2.1) (𝓝[M] t) (𝓝 ((F t).1 - (F t).2.1)) :=
      ((continuous_fst.sub (continuous_fst.comp continuous_snd)).tendsto _).comp lF
    have l12 : Tendsto (fun s => (F s).2.1 - (F s).2.2) (𝓝[M] t) (𝓝 ((F t).2.1 - (F t).2.2)) :=
      (((continuous_fst.comp continuous_snd).sub (continuous_snd.comp continuous_snd)).tendsto _).comp lF
    have g01 : ∀ᶠ s in 𝓝[M] t, (a * d - b * e) / (e * T s + d) ^ 2 * (ax H₂ (-((a * T s + b) / (e * T s + d)) / (2 * π)) / 8) =
        (F s).1 - (F s).2.1 := inM.mono fun s hs => by
      rw [hs.2.2.2, hGdef]; exact (moved_sub_01 a b e d (T s)).symm
    have g12 : ∀ᶠ s in 𝓝[M] t, (a * d - b * e) / (e * T s + d) ^ 2 * (ax H₄ (-((a * T s + b) / (e * T s + d)) / (2 * π)) / 8) =
        (F s).2.1 - (F s).2.2 := inM.mono fun s hs => by
      rw [hs.2.2.2, hGdef]; exact (moved_sub_12 a b e d (T s)).symm
    have hpi : (0 : ℝ) < 2 * π := by have := Real.pi_pos; positivity
    have ypos : ∀ᶠ s in 𝓝[M] t, 0 < -((a * T s + b) / (e * T s + d)) / (2 * π) := inM.mono fun s hs =>
      div_pos (neg_pos.2 (div_neg_of_neg_of_pos hs.2.2.1 hs.2.1)) hpi
    rcases w1.lt_or_eq with hw | hw
    · rcases n1.lt_or_eq with hn | hn
      · -- inside: the match passes to the limit
        have lG : Tendsto G (𝓝[M] t) (𝓝 (G t)) := (hG t ht hw hn).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        rw [hM]
        exact ⟨ht, hw, hn, tendsto_nhds_unique_of_eventuallyEq lF lG (inM.mono fun s hs => hs.2.2.2)⟩
      · -- `τ → 0`: `p − q` is unbounded
        exfalso
        have ly : Tendsto (fun s => -((a * T s + b) / (e * T s + d)) / (2 * π)) (𝓝[M] t) (𝓝[>] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ypos⟩
          have := ((ln.div lw hw.ne').neg).div_const (2 * π)
          rwa [hn, zero_div, neg_zero, zero_div] at this
        have lc : Tendsto (fun s => (a * d - b * e) / (e * T s + d) ^ 2) (𝓝[M] t) (𝓝 ((a * d - b * e) / (e * T t + d) ^ 2)) :=
          tendsto_const_nhds.div (lw.pow 2) (pow_ne_zero 2 hw.ne')
        have big := Tendsto.pos_mul_atTop (div_pos hδ (pow_pos hw 2)) lc ((ax_H₂_zero.comp ly).atTop_div_const (by norm_num : (0 : ℝ) < 8))
        exact not_tendsto_nhds_of_tendsto_atTop (big.congr' g01) _ l01
    · -- `τ → i∞`: `q − r` is unbounded
      exfalso
      have hn : a * T t + b < 0 := by
        refine lt_of_le_of_ne n1 fun h0 => hδ.ne' ?_
        have : a * d - b * e = a * (e * T t + d) - e * (a * T t + b) := by ring
        rw [this, ← hw, h0]; ring
      have lw0 : Tendsto (fun s => e * T s + d) (𝓝[M] t) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨by rw [hw]; exact lw, inM.mono fun s hs => hs.2.1⟩
      have li : Tendsto (fun s => (e * T s + d)⁻¹) (𝓝[M] t) atTop := tendsto_inv_nhdsGT_zero.comp lw0
      have ly : Tendsto (fun s => -((a * T s + b) / (e * T s + d)) / (2 * π)) (𝓝[M] t) atTop := by
        have := (Tendsto.pos_mul_atTop (neg_pos.2 hn) ln.neg li).atTop_div_const hpi
        refine this.congr fun s => ?_
        rw [div_eq_mul_inv (a * T s + b), neg_mul]
      have lc : Tendsto (fun s => (a * d - b * e) / (e * T s + d) ^ 2) (𝓝[M] t) atTop := by
        have := Tendsto.const_mul_atTop hδ ((tendsto_pow_atTop two_ne_zero).comp li)
        refine this.congr fun s => ?_
        simp only [Function.comp, inv_pow, div_eq_mul_inv]
      have big := Tendsto.atTop_mul_pos (by norm_num : (0 : ℝ) < 1 / 8) lc ((ax_H₄_atTop.comp ly).div_const 8)
      exact not_tendsto_nhds_of_tendsto_atTop (big.congr' g12) _ l12
  have hsub : I ⊆ M := by
    refine hI'.subset_of_closure_inter_subset hMo ⟨t₀, ht₀, ?_⟩ hMc
    rw [hM]
    refine ⟨ht₀, w0, n0, ?_⟩
    rw [hFdef, hGdef]
    exact Prod.ext v0.symm (Prod.ext v1.symm v2.symm)
  intro t ht
  have h := hsub ht
  rw [hM] at h
  obtain ⟨-, h1, h2, h3⟩ := h
  rw [hFdef, hGdef] at h3
  refine ⟨h1, h2, h3, ?_⟩
  have e0 : face (c t) 0 = moved th0 a b e d (T t) := congrArg Prod.fst h3
  have e1 : face (c t) 1 = moved th1 a b e d (T t) := congrArg (fun x => x.2.1) h3
  have e2 : face (c t) 2 = moved th2 a b e d (T t) := congrArg (fun x => x.2.2) h3
  rw [← e0, ← e1, ← e2]
  exact (ofFaces_face (c t)).symm

/-- **The Ricci flow of a closed universe is modular for its whole life.** `∂_s g = −2 Ric` for the tree's metric on an open interval `I`, with three
different sides at one moment: at every moment the sides are those of one modular universe, at the time `T` with `T' = e^{−2Σc}`. -/
theorem ricci_flow_whole_life {c : ℝ → Fin 3 → ℝ} {I : Set ℝ} {t₀ : ℝ} (hI : IsOpen I) (hI' : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hf : RH.VortexJoins.IsRicciFlow (fun s => still (c s)) I {x | Real.sin (x 1) ≠ 0}) (h01 : c t₀ 0 < c t₀ 1) (h12 : c t₀ 1 < c t₀ 2) :
    ∃ (T : ℝ → ℝ) (a b e d : ℝ), (∀ t ∈ I, HasDerivAt T (Real.exp (2 * ∑ k, c t k))⁻¹ t) ∧ 0 < a * d - b * e ∧
      ∀ t ∈ I, 0 < e * T t + d ∧ a * T t + b < 0 ∧
        (face (c t) 0, face (c t) 1, face (c t) 2) = movedAll a b e d (T t) ∧
          c t = ofFaces (moved th0 a b e d (T t)) (moved th1 a b e d (T t)) (moved th2 a b e d (T t)) := by
  rw [isRicciFlow_still_iff] at hf
  have cc : ∀ i, ContinuousOn (fun s => c s i) I := fun i t ht => (hf t ht i).continuousAt.continuousWithinAt
  have cv : ContinuousOn (fun t => (Real.exp (2 * ∑ k, c t k))⁻¹) I :=
    ((continuousOn_const.mul (continuousOn_finsetSum _ fun i _ => cc i)).rexp).inv₀ fun t _ => Real.exp_ne_zero _
  have hT : ∀ t ∈ I, HasDerivAt (fun t => ∫ s in t₀..t, (Real.exp (2 * ∑ k, c s k))⁻¹) (Real.exp (2 * ∑ k, c t k))⁻¹ t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right ((cv.mono (hI'.ordConnected.uIcc_subset ht₀ ht)).intervalIntegrable)
      (cv.stronglyMeasurableAtFilter hI t ht) (cv.continuousAt (hI.mem_nhds ht))
  obtain ⟨a, b, e, d, h1, h2⟩ := whole_life hI hI' ht₀ cv hT (fun t ht i => (hf t ht i).congr_deriv (div_eq_inv_mul _ _)) h01 h12
  exact ⟨_, a, b, e, d, hT, h1, h2⟩

/-- **The order of the sides never changes**: under the Ricci flow, three different sides stay different, in the same order, for the whole life of the
universe. -/
theorem order_kept {c : ℝ → Fin 3 → ℝ} {I : Set ℝ} {t₀ : ℝ} (hI : IsOpen I) (hI' : IsPreconnected I) (ht₀ : t₀ ∈ I)
    (hf : RH.VortexJoins.IsRicciFlow (fun s => still (c s)) I {x | Real.sin (x 1) ≠ 0}) (h01 : c t₀ 0 < c t₀ 1) (h12 : c t₀ 1 < c t₀ 2) :
    ∀ t ∈ I, c t 0 < c t 1 ∧ c t 1 < c t 2 := by
  obtain ⟨T, a, b, e, d, -, hδ, h⟩ := ricci_flow_whole_life hI hI' ht₀ hf h01 h12
  intro t ht
  obtain ⟨hw, hn, hF, -⟩ := h t ht
  have hy : 0 < -((a * T t + b) / (e * T t + d)) / (2 * π) :=
    div_pos (neg_pos.2 (div_neg_of_neg_of_pos hn hw)) (by have := Real.pi_pos; positivity)
  obtain ⟨h2, h4⟩ := ax_pos hy
  have hk : 0 < (a * d - b * e) / (e * T t + d) ^ 2 := div_pos hδ (pow_pos hw 2)
  have e0 : face (c t) 0 = moved th0 a b e d (T t) := congrArg Prod.fst hF
  have e1 : face (c t) 1 = moved th1 a b e d (T t) := congrArg (fun x => x.2.1) hF
  have e2 : face (c t) 2 = moved th2 a b e d (T t) := congrArg (fun x => x.2.2) hF
  have d1 : face (c t) 1 < face (c t) 0 := sub_pos.1 (by rw [e0, e1, moved_sub_01]; exact mul_pos hk (by linarith))
  have d2 : face (c t) 2 < face (c t) 1 := sub_pos.1 (by rw [e1, e2, moved_sub_12]; exact mul_pos hk (by linarith))
  have g1 : Real.exp (2 * c t 2) * Real.exp (2 * c t 0) < Real.exp (2 * c t 2) * Real.exp (2 * c t 1) := by
    rw [mul_comm (Real.exp (2 * c t 2)) (Real.exp (2 * c t 1))]; exact d1
  have g2 : Real.exp (2 * c t 0) * Real.exp (2 * c t 1) < Real.exp (2 * c t 0) * Real.exp (2 * c t 2) := by
    rw [mul_comm (Real.exp (2 * c t 0)) (Real.exp (2 * c t 2))]; exact d2
  have r1 := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left g1 (Real.exp_pos _).le)
  have r2 := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left g2 (Real.exp_pos _).le)
  exact ⟨by linarith, by linarith⟩

end RH.HalphenFlow

#print axioms RH.HalphenFlow.match_values
#print axioms RH.HalphenFlow.ax_H₂_zero
#print axioms RH.HalphenFlow.whole_life
#print axioms RH.HalphenFlow.ricci_flow_whole_life
#print axioms RH.HalphenFlow.order_kept
