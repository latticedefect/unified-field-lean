import Vendor.Whole.Jan02.ColourRoot.Joint

/-!
# Gravity's waves are the same with colour in the space

`RH.GravityLaw.QuantumWalls.dirichlet_walls` has the solutions of gravity's equation at one point tending, toward the singularity, to the Laplacian of the table with zero
on the walls, whose eigenfunctions are the Hecke waves. Here the `SU(2)` field is in the space too, with its motion and its commutators.

* `with'`: a wave of the geometry times a state of the field, as a joint state; `geo_dom`: the component of a joint state along a state of the field that is unchanged when
  the colours are permuted is a wave of gravity alone, with no more energy.
* **`colour_tendsto`**: the solution of the joint equation with the source `f ⊗ χ` tends to gravity's own limit times `χ`.
* **`walls_with_colour`**: so the limit is zero beyond the walls and solves `L u = f − (1 + η) u` on the tile; the energy of the field goes to zero; the field stays in the
  state `χ`.

**Why.** The field enters with the weights `s² e^(−2β_i)`, each on the same plane `β_i = 0` as gravity's own wall and half as steep. Its energy is a sum of squares, so it
can only push out (`geo_dom`), and on a cut-off wave it weighs nothing in the limit (`wt_cut`).

**Not here.** States of the field that change when the colours are permuted: the geometry's part is then not odd, and waves of the larger triangle come in.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourRoot

open MeasureTheory Set Filter Topology UpperHalfPlane Submodule
open RH.GravityLaw.BianchiNine RH.BilliardBound RH.GravityLaw.QuantumWalls RH.ColourPoint RH.GravityLaw.WaveBasis
open scoped InnerProductSpace ContDiff ComplexConjugate ENNReal

/-! ## 1. Gravity times a state of the field -/

/-- A wave of the geometry with its energy, times a state of the field. -/
def with' (χ : Fs) : Q4 →L[ℂ] JS :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin 4 ⊕ (Fin 3 ⊕ Fin 3) => LK).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi (Sum.elim (fun k => tens χ ∘L pr k) fun _ => 0)

theorem with_inl (χ : Fs) (U : Q4) (k : Fin 4) : with' χ U (.inl k) = tens χ (U k) := rfl
theorem with_inr (χ : Fs) (U : Q4) (p : Fin 3 ⊕ Fin 3) : with' χ U (.inr p) = 0 := rfl

theorem norm_with (χ : Fs) (U : Q4) : ‖with' χ U‖ = ‖χ‖ * ‖U‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  simp only [with_inl, with_inr, norm_tens, mul_pow, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]

theorem inner_with (χ : Fs) (U : Q4) (x : JS) : ⟪with' χ U, x⟫_ℂ = ⟪U, geo χ x⟫_ℂ := by
  rw [inner_JS, PiLp.inner_apply]
  simp only [with_inl, with_inr, inner_tens, inner_zero_left, Finset.sum_const_zero, add_zero, geo_apply]

/-- For a state of norm one it keeps the norm. -/
def withI (χ : Fs) (h : ‖χ‖ = 1) : Q4 →ₗᵢ[ℂ] JS := ⟨(with' χ).toLinearMap, fun U => by
  show ‖with' χ U‖ = ‖U‖
  rw [norm_with, h, one_mul]⟩

theorem adj_with (χ : Fs) (h : ‖χ‖ = 1) (x : JS) : ContinuousLinearMap.adjoint (withI χ h).toContinuousLinearMap x = geo χ x := by
  refine ext_inner_left ℂ fun U => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]; exact inner_with χ U x

theorem src_tens (χ : Fs) (f : L2) : src (tens χ f) = with' χ (emb f) := by
  refine PiLp.ext fun i => ?_
  rcases i with k | p
  · fin_cases k
    · rfl
    · exact (map_zero (tens χ)).symm
    · exact (map_zero (tens χ)).symm
    · exact (map_zero (tens χ)).symm
  · rfl

theorem mem_odd0 (U : Q4) : U ∈ odd0 ↔ ∀ g : {g : W // (g : Equiv.Perm ℍ) ∈ relabelGroup}, compW g.1 (U 0) - (chi g.1 : ℂ) • U 0 = 0 := by
  unfold odd0; rw [Submodule.mem_iInf]; rfl

/-- **The field can only push out**: along a state of the field that is unchanged when the colours are permuted, a joint state is a wave of gravity alone. -/
theorem geo_dom {a b : ℝ} {q : ℍ → ℝ} {s : ℝ} {χ : Fs} (hχ : ∀ σ, perm σ χ = χ) {x : JS} (hx : x ∈ joint a b q s) : geo χ x ∈ dom q := by
  obtain ⟨h1, h2, -⟩ := mem_joint.1 hx
  refine ⟨?_, (h1 χ).2⟩
  rw [base_eq]
  refine ⟨(h1 χ).1, (mem_odd0 _).2 fun g => ?_⟩
  obtain ⟨σ, hσ⟩ := relabel_perm g.2
  have h := h2 g.1 σ χ ⟨g.2, hσ⟩
  rw [symK, hχ σ] at h
  exact h

/-! ## 2. Waves that the field does not see in the limit -/

section recover

variable {Y : ℝ} {Φ : ℂ → ℂ}

/-- A cut-off wave times a smooth state of the field, with the pieces of its energy on the slice `s`. -/
def rec' (a b c η : ℝ) (h : Cut Y Φ) (χ₀ : Test (Fin 3)) (s : ℝ) : JS :=
  WithLp.toLp 2 (Sum.elim (fun k => tens (toSt χ₀) (cutV h (fun z => √(qs c η s z)) (Real.continuous_sqrt.comp (continuous_qs c η s)) k))
    fun p => tens (toSt (piece (fld a b) (some p) χ₀)) (cutC h (fun z => ((wt s p z : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (continuous_wt s p))))

theorem rec_mem (a b : ℝ) {c η : ℝ} (h : Cut Y Φ) (hR : RelPt fun z : ℍ => Φ z) {χ₀ : Test (Fin 3)} (hχ : ∀ σ, perm σ (toSt χ₀) = toSt χ₀) (s : ℝ) :
    rec' a b c η h χ₀ s ∈ joint a b (qs c η s) s := by
  set t := cutV h (fun z => √(qs c η s z)) (Real.continuous_sqrt.comp (continuous_qs c η s)) with ht
  have hd : t ∈ dom (qs c η s) := cutV_mem_dom h hR (continuous_qs c η s)
  have hb : t ∈ base0 ⊓ odd0 := hd.1
  have hg : ∀ κ, geo κ (rec' a b c η h χ₀ s) = ⟪κ, toSt χ₀⟫_ℂ • t := fun κ => PiLp.ext fun k => cmp_tens κ (toSt χ₀) (t k)
  refine mem_joint.2 ⟨fun κ => ?_, fun g σ κ hgo => ?_, fun p θ ζ hA => ?_⟩
  · rw [hg]
    exact ⟨Submodule.smul_mem _ _ hb.1, Submodule.smul_mem _ _ hd.2⟩
  · have h1 : compW g (t 0) - (chi g : ℂ) • t 0 = 0 := (mem_odd0 t).1 hb.2 ⟨g, hgo.1⟩
    have h3 : ⟪perm σ κ, toSt χ₀⟫_ℂ = ⟪κ, toSt χ₀⟫_ℂ := by
      conv_lhs => rw [← hχ σ]
      exact (perm σ).inner_map_map _ _
    show compW g (cmp κ (tens (toSt χ₀) (t 0))) - (chi g : ℂ) • cmp (perm σ κ) (tens (toSt χ₀) (t 0)) = 0
    rw [cmp_tens, cmp_tens, h3, map_smul, smul_comm (chi g : ℂ), ← smul_sub, h1, smul_zero]
  · show (cmp θ (tens (toSt (piece (fld a b) (some p) χ₀)) (cutC h _ _)) : ℍ → ℂ) =ᵐ[volume] fun z => ((wt s p z : ℝ) : ℂ) * cmp ζ (tens (toSt χ₀) (t 0)) z
    rw [cmp_tens, cmp_tens, hA χ₀]
    filter_upwards [Lp.coeFn_smul ⟪ζ, toSt χ₀⟫_ℂ (cutC h (fun z => ((wt s p z : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (continuous_wt s p))),
      Lp.coeFn_smul ⟪ζ, toSt χ₀⟫_ℂ (t 0), cutC_ae h (fun z => ((wt s p z : ℝ) : ℂ)) (Complex.continuous_ofReal.comp (continuous_wt s p)),
      cutV_zero h (fun z => √(qs c η s z)) (Real.continuous_sqrt.comp (continuous_qs c η s))] with z e1 e2 e3 e4
    rw [e1, e2, Pi.smul_apply, Pi.smul_apply, e3, ht, e4, smul_eq_mul, smul_eq_mul]
    by_cases hz : z ∈ bigTable
    · simp only [indicator_of_mem hz]; ring
    · simp only [indicator_of_notMem hz, mul_zero]

theorem rec_tendsto (a b : ℝ) {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (h : Cut Y Φ) (χ₀ : Test (Fin 3)) :
    Tendsto (rec' a b c η h χ₀) atTop (𝓝 (with' (toSt χ₀) (cutV h (fun _ => √η) continuous_const))) := by
  refine ((PiLp.continuous_toLp 2 fun _ : Fin 4 ⊕ (Fin 3 ⊕ Fin 3) => LK).tendsto _).comp (tendsto_pi_nhds.2 fun i => ?_)
  rcases i with k | p
  · exact (((tens (toSt χ₀)).continuous.comp (pr k).continuous).tendsto _).comp (cutV_tendsto h hc hη)
  · have h1 := ((tens (toSt (piece (fld a b) (some p) χ₀))).continuous.tendsto 0).comp (wt_cut h p)
    rw [map_zero] at h1
    exact h1

end recover

/-! ## 3. The limit, for a smooth state of the field -/

theorem src_smul (c : ℂ) (F : LK) : src (c • F) = c • src F := by
  refine PiLp.ext fun i => ?_
  rcases i with k | p
  · fin_cases k
    · rfl
    · exact (smul_zero c).symm
    · exact (smul_zero c).symm
    · exact (smul_zero c).symm
  · exact (smul_zero c).symm

theorem tens_smul (c : ℂ) (χ : Fs) (u : L2) : tens (c • χ) u = c • tens χ u := by
  refine Lp.ext ?_
  filter_upwards [tens_ae (c • χ) u, tens_ae χ u, Lp.coeFn_smul c (tens χ u)] with z a b d
  rw [a, d, Pi.smul_apply, b, smul_comm]

theorem with_smul (c : ℂ) (χ : Fs) (U : Q4) : with' (c • χ) U = c • with' χ U := by
  refine PiLp.ext fun i => ?_
  rcases i with k | p
  · exact tens_smul c χ (U k)
  · exact (smul_zero c).symm

theorem with_sub (χ χ' : Fs) (U : Q4) : with' (χ - χ') U = with' χ U - with' χ' U := by
  refine PiLp.ext fun i => ?_
  rcases i with k | p
  · exact tens_sub χ χ' (U k)
  · exact (sub_zero (0 : LK)).symm

theorem tendsto_unit (a b : ℝ) {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (f : L2) {χ₀ : Test (Fin 3)} (h1 : ‖toSt χ₀‖ = 1) (hχ : ∀ σ, perm σ (toSt χ₀) = toSt χ₀) :
    Tendsto (fun s => sol a b (qs c η s) s (tens (toSt χ₀) f)) atTop (𝓝 (with' (toSt χ₀) (limQ η f))) := by
  have h := tendsto_with_weight (fun s => dom (qs c η s)) (fun s => joint a b (qs c η s) s) (withI (toSt χ₀) h1) (F := emb f) (w := limQ η f) (T := tests η)
    (waveQ_tendsto hc hη f) (fun s x hx => by rw [adj_with]; exact geo_dom hχ hx) (by
      rintro t ⟨ψ, s₀, lam, h, n, hn, rfl⟩
      exact ⟨rec' a b c η (cut_cw h (one_le_cast hn)) χ₀, .of_forall fun s => rec_mem a b _ (relPt_cw h n) hχ s, rec_tendsto a b hc hη _ χ₀⟩)
    (starProjection_apply_mem _ _)
  refine h.congr fun s => ?_
  rw [sol, src_tens]; rfl

theorem sol_smul (a b : ℝ) (q : ℍ → ℝ) (s : ℝ) (c : ℂ) (F : LK) : sol a b q s (c • F) = c • sol a b q s F := by
  rw [sol, src_smul, map_smul]; rfl

theorem tendsto_smooth (a b : ℝ) {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (f : L2) {χ₀ : Test (Fin 3)} (hχ : ∀ σ, perm σ (toSt χ₀) = toSt χ₀) :
    Tendsto (fun s => sol a b (qs c η s) s (tens (toSt χ₀) f)) atTop (𝓝 (with' (toSt χ₀) (limQ η f))) := by
  by_cases h0 : toSt χ₀ = 0
  · have e : ∀ s, sol a b (qs c η s) s (tens (toSt χ₀) f) = 0 := fun s => by
      have h1 : tens (toSt χ₀) f = (0 : ℂ) • tens (toSt χ₀) f := by rw [← tens_smul, zero_smul, h0]
      rw [h1, sol_smul, zero_smul]
    have e2 : with' (toSt χ₀) (limQ η f) = 0 := norm_eq_zero.1 (by rw [norm_with, h0, norm_zero, zero_mul])
    simp only [e, e2]; exact tendsto_const_nhds
  have n0 : ‖toSt χ₀‖ ≠ 0 := norm_ne_zero_iff.2 h0
  obtain ⟨χ₁, h1, h2⟩ : ∃ χ₁ : Test (Fin 3), ‖toSt χ₁‖ = 1 ∧ toSt χ₀ = ((‖toSt χ₀‖ : ℝ) : ℂ) • toSt χ₁ := by
    refine ⟨((‖toSt χ₀‖⁻¹ : ℝ) : ℂ) • χ₀, ?_, ?_⟩
    · rw [map_smul, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    · rw [map_smul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ n0, Complex.ofReal_one, one_smul]
  generalize ((‖toSt χ₀‖ : ℝ) : ℂ) = r at h2
  have r0 : r ≠ 0 := fun h => h0 (by rw [h2, h, zero_smul])
  have h3 : ∀ σ, perm σ (toSt χ₁) = toSt χ₁ := fun σ => by
    have h4 := hχ σ
    rw [h2, map_smul] at h4
    exact smul_right_injective Fs r0 h4
  have h5 := (tendsto_unit a b hc hη f h1 h3).const_smul r
  rw [← with_smul, ← h2] at h5
  refine h5.congr fun s => ?_
  rw [← sol_smul, ← tens_smul, ← h2]

/-! ## 4. Every state of the field -/

/-- A test function with the colours permuted. -/
def permT (σ : Equiv.Perm (Fin 3)) (f : Test (Fin 3)) : Test (Fin 3) :=
  ⟨fun φ => f.1 (φ ∘ σ), (smooth f).comp (by fun_prop),
    (cpt f).comp_homeomorph (LinearEquiv.funCongrLeft ℝ ℝ σ).toContinuousLinearEquiv.toHomeomorph⟩

theorem toSt_permT (σ : Equiv.Perm (Fin 3)) (f : Test (Fin 3)) : toSt (permT σ f) = perm σ (toSt f) := by
  refine Lp.ext ?_
  filter_upwards [toSt_ae (permT σ f), perm_ae σ (toSt f), (perm_volume σ).quasiMeasurePreserving.ae (toSt_ae f)] with φ a b c
  rw [a, b, c]; rfl

/-- The mean over the permutations of the colours. -/
def mean (x : Fs) : Fs := (1 / 6 : ℂ) • ∑ σ : Equiv.Perm (Fin 3), perm σ x

theorem card_perm : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by decide

theorem mean_fixed {x : Fs} (h : ∀ σ, perm σ x = x) : mean x = x := by
  simp only [mean, h, Finset.sum_const, card_perm]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]; norm_num

theorem perm_mean (τ : Equiv.Perm (Fin 3)) (x : Fs) : perm τ (mean x) = mean x := by
  rw [mean, map_smul, map_sum]
  simp only [perm_mul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft τ) fun σ => perm σ x

theorem norm_mean_sub (x y : Fs) : ‖mean x - mean y‖ ≤ ‖x - y‖ := by
  have e : mean x - mean y = (1 / 6 : ℂ) • ∑ σ : Equiv.Perm (Fin 3), perm σ (x - y) := by simp only [mean, map_sub, Finset.sum_sub_distrib, smul_sub]
  rw [e, norm_smul]
  have h : ‖∑ σ : Equiv.Perm (Fin 3), perm σ (x - y)‖ ≤ 6 * ‖x - y‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [LinearIsometry.norm_map, Finset.sum_const, card_perm, nsmul_eq_mul]; norm_num
  have h6 : ‖(1 / 6 : ℂ)‖ = 1 / 6 := by norm_num
  rw [h6]; linarith

/-- Smooth states that are unchanged when the colours are permuted are dense among such states. -/
theorem exists_smooth {χ : Fs} (hχ : ∀ σ, perm σ χ = χ) {ε : ℝ} (hε : 0 < ε) :
    ∃ χ₀ : Test (Fin 3), (∀ σ, perm σ (toSt χ₀) = toSt χ₀) ∧ ‖χ - toSt χ₀‖ < ε := by
  obtain ⟨f, hf⟩ := Metric.denseRange_iff.1 (dense_toSt (ι := Fin 3)) χ ε hε
  rw [dist_eq_norm] at hf
  have e : toSt ((1 / 6 : ℂ) • ∑ σ : Equiv.Perm (Fin 3), permT σ f) = mean (toSt f) := by
    rw [map_smul, map_sum]; simp only [toSt_permT]; rfl
  refine ⟨_, fun σ => by rw [e, perm_mean], ?_⟩
  rw [e]
  conv_lhs => rw [← mean_fixed hχ]
  exact (norm_mean_sub _ _).trans_lt hf

theorem norm_src (F : LK) : ‖src F‖ = ‖F‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Fin.sum_univ_four]
  show ‖F‖ ^ 2 + ‖(0 : LK)‖ ^ 2 + ‖(0 : LK)‖ ^ 2 + ‖(0 : LK)‖ ^ 2 + ∑ _p : Fin 3 ⊕ Fin 3, ‖(0 : LK)‖ ^ 2 = _
  simp

theorem src_sub (F G : LK) : src (F - G) = src F - src G := by
  have h := src_smul (-1) G
  refine PiLp.ext fun i => ?_
  rcases i with k | p
  · fin_cases k
    · rfl
    · exact (sub_zero (0 : LK)).symm
    · exact (sub_zero (0 : LK)).symm
    · exact (sub_zero (0 : LK)).symm
  · exact (sub_zero (0 : LK)).symm

theorem sol_sub_le (a b : ℝ) (q : ℍ → ℝ) (s : ℝ) (F G : LK) : ‖sol a b q s F - sol a b q s G‖ ≤ ‖F - G‖ := by
  rw [sol, sol, ← map_sub, ← src_sub, ← norm_src (F - G)]
  exact norm_starProjection_apply_le _ _

/-- **The joint solutions tend to gravity's own limit, times the state of the field.** -/
theorem colour_tendsto (a b : ℝ) {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) (f : L2) {χ : Fs} (hχ : ∀ σ, perm σ χ = χ) :
    Tendsto (fun s => sol a b (qs c η s) s (tens χ f)) atTop (𝓝 (with' χ (limQ η f))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set N := ‖f‖ + ‖limQ η f‖ + 1 with hN
  have N0 : 0 < N := by positivity
  obtain ⟨χ₀, h1, h2⟩ := exists_smooth hχ (by positivity : 0 < ε / (3 * N))
  have small : ‖χ - toSt χ₀‖ * N < ε / 3 := by
    have := mul_lt_mul_of_pos_right h2 N0
    calc _ < ε / (3 * N) * N := this
      _ = ε / 3 := by field_simp
  have p0 := norm_nonneg (χ - toSt χ₀)
  have f0 := norm_nonneg f
  have l0 := norm_nonneg (limQ η f)
  filter_upwards [(tendsto_smooth a b hc hη f h1).eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 3))] with s hs
  have a1 : ‖sol a b (qs c η s) s (tens χ f) - sol a b (qs c η s) s (tens (toSt χ₀) f)‖ < ε / 3 := by
    refine (sol_sub_le _ _ _ _ _ _).trans_lt ?_
    rw [← tens_sub, norm_tens]; nlinarith
  have a2 : ‖with' (toSt χ₀) (limQ η f) - with' χ (limQ η f)‖ < ε / 3 := by
    rw [norm_sub_rev, ← with_sub, norm_with]; nlinarith
  have a3 : dist (sol a b (qs c η s) s (tens (toSt χ₀) f)) (with' (toSt χ₀) (limQ η f)) < ε / 3 := hs
  calc dist (sol a b (qs c η s) s (tens χ f)) (with' χ (limQ η f)) ≤ _ := dist_triangle4 _ (sol a b (qs c η s) s (tens (toSt χ₀) f)) (with' (toSt χ₀) (limQ η f)) _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [dist_eq_norm, dist_eq_norm (with' (toSt χ₀) _)]
        exact add_lt_add (add_lt_add a1 a3) a2
    _ = ε := by ring

/-- **Gravity's walls with colour in the space.** For every strength of gravity's potential `c > 0`, all strengths `a`, `b` of the field's motion and of its magnetic part,
every `η ≥ 0`, every wave `f` of the geometry that is odd under the relabellings of the sides and every state `χ` of the field that is unchanged when the colours are
permuted: let `u_s` be the joint state of finite energy with
`(hypLap + c s² wallPot(−β) + 1 + η + s² Σ e^(−2β_i) (−a² ∂_i² + b² (φ_i − φ_j φ_k)²)) u_s = f ⊗ χ` (`sol_weak`). Toward the singularity, `s → ∞`:

1. `u_s → u ⊗ χ`, where `u` is the limit for gravity alone;
2. the energy of the field, all six pieces, goes to zero;
3. `u` is zero beyond the walls;
4. on the tile `L u = f − (1 + η) u` for the Laplacian `L` with zero on the walls, whose eigenfunctions are the Hecke waves. -/
theorem walls_with_colour (a b : ℝ) {c η : ℝ} (hc : 0 < c) (hη : 0 ≤ η) {f : L2} (hf : RelOdd f) {χ : Fs} (hχ : ∀ σ, perm σ χ = χ) :
    ∃ u : L2, Tendsto (fun s => wave (qs c η s) f) atTop (𝓝 u) ∧ Tendsto (fun s => sol a b (qs c η s) s (tens χ f) (.inl 0)) atTop (𝓝 (tens χ u)) ∧
      (∀ p, Tendsto (fun s => sol a b (qs c η s) s (tens χ f) (.inr p)) atTop (𝓝 0)) ∧ (∀ᵐ z, z ∉ bigTable → u z = 0) ∧
      (res u, res f - ((1 + η : ℝ) : ℂ) • res u) ∈ lapOp.closure.graph := by
  have h := colour_tendsto a b hc hη f hχ
  obtain ⟨U, h1, h2, h3, -, h5⟩ := dirichlet_walls hc hη hf
  have e : U = limQ η f := tendsto_nhds_unique h1 (waveQ_tendsto hc hη f)
  subst e
  exact ⟨limQ η f 0, h2, ((at' (.inl 0)).continuous.tendsto _).comp h, fun p => ((at' (.inr p)).continuous.tendsto _).comp h, h3, h5⟩

end RH.ColourRoot

end

#print axioms RH.ColourRoot.walls_with_colour
