import Vendor.Whole.Dec30.ShannonGravity.StiffTools

/-!
# However stiff the springs between the points, the first gap of the ring stays bounded

`gapN T n ε = λ_1(ε) − λ_0(ε)` is the first gap of `n + 1` points of the modular table tied in a ring by the coupling `ε ∑_i d(z_i, z_{i+1})²` (`RootIILimit/SeedGap.lean`).

* **`gap_bounded`**: for every number of points there is a `C` with `gapN T n ε ≤ C` at every coupling `ε ≥ 0`.
* **`gap_le_points`**: `C = K (n + 1)`, one `K` for every number of points, every coupling and every wave system.
* **`gap_over_sqrt`**: `gapN T n ε / √ε → 0` as `ε → ∞`.

**The argument.** Let `v` be the lowest state, `|v|²` its law, and suppose the gap is large.
1. `spread_le`: a function of one point with bounded slopes and mean `0` in the law has mean square at most `2 C²/gap`: a phase costs little, and little energy means near the line of `v`.
2. `exists_centre`, `law_eq`: there are `μ` and `p` for which `sin (arctan (log y − μ))` and `sin (arctan ((x − p)/y))` of the point `0` have mean `0` (intermediate value theorem), and by the
   rotation of the ring the same `μ` and `p` serve every point.
3. `mass_ge`: so from a gap of `1638416 (n + 1)` on, three quarters of the law have all the points in one small disc. `exists_local`: cutting there costs a bounded energy.
4. `exists_placed`: that state, taken off the walls, is carried by one affine map to a small disc around `β + 2i`; the coupling does not notice, since it depends on the distances only.
5. `gap_le_of_two`: do it at `β = 1/8` and at `β = 3/8`. Two orthogonal states with bounded energy above the lowest one: at most one of them is the lowest state, so the gap is bounded.

**What it teaches.** The coupling is a function of the distances, so a cluster of points tied however hard is free to be anywhere in the table, and the table has room for two copies of a small
cluster. What the first level above the ground costs is a change of place of the whole cluster. Reading, not a theorem here: the vibrations of springs of stiffness `ε` go up like `√ε`
(`lamN_le_sqrt` of `SpeedGround.lean` is the upper bound of that size for `λ_0`), and `gap_over_sqrt` says the gap does not go up with them.

**Triviality check.** For one point (`n = 0`) the coupling is `0` and the gap does not move; the statement is about `n ≥ 1`. The tree had `lamN_bounds`, `λ_k(ε) ≤ (1 + ε/π²) λ_k(0)`, linear in `ε`,
and `lamN_le_sqrt` for `λ_0`; neither bounds the gap uniformly in `ε`. The upper bounds of `(n + 1) · gapN` in `RunGap.lean`, `SeedCollapse.lean` and `SplitGap.lean` assume limit fields; here nothing is
assumed but `T`, a Hilbert basis of waves, as everywhere in `ManyPoints/`. `gap_over_sqrt` is a corollary of `gap_bounded`.

Used by name: `gapN`, `gapN_pos`, `gap_le_enN` (`SeedGap.lean`), `enN`, `enN_vac`, `enN_nonneg` (`TimesEnergy.lean`), `vac`, `norm_vac`, `RN_vac` (`ManyPoints/Lattice.lean`, `Vacuum.lean`), `mp_perm`,
`RN_ae` (`Shift.lean`), `dense_toQ`, `embN_injective` (`Geometry.lean`), `lamN_lower_bound`, `energyN` (`Coupled.lean`), `integrable_coupling`, `integrable_normsq`, `norm_sq_eq_integral`
(`CircleBox/SpaceWeight.lean`), and `cut_all`, `cut_small`, `off_walls`, `moved` of `StiffTools.lean`. New: the statements above.

**What is not here.** That the first excited state itself is a common motion: only its energy is bounded. The limit of the gap as `ε → ∞`, or that it has one; a lower bound at large `ε`; that the
bound in `n` is sharp (one expects a heavier cluster to have a smaller gap, not a larger one); the value of `K`, which contains the slope of a bump function; that any excited level is of the size
`√ε`; the continuum of points.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- As in `WallCrossing.lean`.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.StiffLattice

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.RootIILimit
open RH.GravityLaw.CircleBox (norm_sq_eq_integral integrable_normsq integrable_coupling)

open scoped Topology InnerProductSpace NNReal Real ComplexConjugate

section two

variable {κ : Type*} (T : WaveSystem κ) (n : ℕ)

/-! ## 1. The law of a point in the lowest state -/

section law

variable {ε : ℝ} (hε : 0 ≤ ε)

/-- The lowest state has the same modulus after a rotation of the ring. -/
theorem vac_rot : ∀ᵐ z ∂muN (n + 1), ‖vac T (n + 1) hε (z ∘ finRotate (n + 1))‖ = ‖vac T (n + 1) hε z‖ := by
  obtain ⟨c, hc, h⟩ := RN_vac T (n + 1) hε
  filter_upwards [RN_ae (finRotate (n + 1)) (vac T (n + 1) hε), Lp.coeFn_smul c (vac T (n + 1) hε)] with z h1 h2
  rw [← h1, h, h2, Pi.smul_apply, norm_smul, hc, one_mul]

/-- **Every point of the ring has the law of the point `0` in the lowest state.** -/
theorem law_eq {f : ℍ → ℝ} (hf : Continuous f) (i : Fin (n + 1)) :
    ∫ z, f (z i) * ‖vac T (n + 1) hε z‖ ^ 2 ∂muN (n + 1) = ∫ z, f (z 0) * ‖vac T (n + 1) hε z‖ ^ 2 ∂muN (n + 1) := by
  have step : ∀ k : Fin (n + 1), ∫ z, f (z (finRotate (n + 1) k)) * ‖vac T (n + 1) hε z‖ ^ 2 ∂muN (n + 1) =
      ∫ z, f (z k) * ‖vac T (n + 1) hε z‖ ^ 2 ∂muN (n + 1) := fun k => by
    let G : (Fin (n + 1) → ℍ) → ℝ := fun z => f (z k) * ‖vac T (n + 1) hε z‖ ^ 2
    have hG : AEStronglyMeasurable G (muN (n + 1)) :=
      (hf.comp (continuous_apply k)).aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2)
    have h2 := integral_map (mp_perm (finRotate (n + 1))).measurable.aemeasurable (by rw [(mp_perm (finRotate (n + 1))).map_eq]; exact hG)
    rw [(mp_perm (finRotate (n + 1))).map_eq] at h2
    refine Eq.trans (integral_congr_ae ?_) h2.symm
    filter_upwards [vac_rot T n hε] with z hz
    show _ = f (z (finRotate (n + 1) k)) * ‖vac T (n + 1) hε (z ∘ finRotate (n + 1))‖ ^ 2
    rw [hz]
  induction i using Fin.induction with
  | zero => rfl
  | succ k ih =>
    rw [← ih, ← step k.castSucc]
    congr 1
    funext z
    rw [finRotate_apply, Fin.coeSucc_eq_succ]

theorem mass_vac : ∫ z, ‖vac T (n + 1) hε z‖ ^ 2 ∂muN (n + 1) = 1 := by
  rw [← norm_sq_eq_integral, norm_vac, one_pow]

theorem int_vac : Integrable (fun z => ‖vac T (n + 1) hε z‖ ^ 2) (muN (n + 1)) := integrable_normsq _

/-- A bounded continuous function of one point against the law of the lowest state. -/
theorem int_mul_vac {f : (Fin (n + 1) → ℍ) → ℝ} (hf : Continuous f) (h1 : ∀ z, |f z| ≤ 1) :
    Integrable (fun z => f z * ‖vac T (n + 1) hε z‖ ^ 2) (muN (n + 1)) :=
  (int_vac T n hε).mono' (hf.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable _).norm.pow 2)) (ae_of_all _ fun z => by
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖vac T (n + 1) hε z‖)]
    exact mul_le_of_le_one_left (sq_nonneg _) (h1 z))

/-- **There is a centre**: a family of functions of the point `0` that goes from one end of the line to the other has a member whose sine has mean `0`. -/
theorem exists_centre (t : ℝ → ℍ → ℝ) (h1 : ∀ s, Continuous (t s)) (h2 : ∀ z, Continuous fun s => t s z) (h3 : ∀ z, Tendsto (fun s => t s z) atTop atBot)
    (h4 : ∀ z, Tendsto (fun s => t s z) atBot atTop) :
    ∃ s, ∫ z, Real.sin (Real.arctan (t s (z 0))) * ‖vac T (n + 1) hε z‖ ^ 2 ∂muN (n + 1) = 0 := by
  set Φ : ℝ → ℝ := fun s => ∫ z, Real.sin (Real.arctan (t s (z 0))) * ‖vac T (n + 1) hε z‖ ^ 2 ∂muN (n + 1) with hΦ
  have hm : ∀ s, AEStronglyMeasurable (fun z : Fin (n + 1) → ℍ => Real.sin (Real.arctan (t s (z 0))) * ‖vac T (n + 1) hε z‖ ^ 2) (muN (n + 1)) := fun s =>
    (int_mul_vac T n hε (f := fun z => Real.sin (Real.arctan (t s (z 0))))
      (Real.continuous_sin.comp (Real.continuous_arctan.comp ((h1 s).comp (continuous_apply 0)))) fun z => Real.abs_sin_le_one _).1
  have hb : ∀ s, ∀ᵐ z ∂muN (n + 1), ‖Real.sin (Real.arctan (t s (z 0))) * ‖vac T (n + 1) hε z‖ ^ 2‖ ≤ ‖vac T (n + 1) hε z‖ ^ 2 := fun s =>
    ae_of_all _ fun z => by
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg ‖vac T (n + 1) hε z‖)]
      exact mul_le_of_le_one_left (sq_nonneg _) (Real.abs_sin_le_one _)
  have hc : Continuous Φ := continuous_of_dominated hm hb (int_vac T n hε) (ae_of_all _ fun z =>
    (Real.continuous_sin.comp (Real.continuous_arctan.comp (h2 (z 0)))).mul continuous_const)
  have lt : Tendsto Φ atTop (𝓝 (-1)) := by
    have k := tendsto_integral_filter_of_dominated_convergence (l := atTop) (μ := muN (n + 1)) (f := fun z => -1 * ‖vac T (n + 1) hε z‖ ^ 2)
      (fun z => ‖vac T (n + 1) hε z‖ ^ 2) (Eventually.of_forall hm) (Eventually.of_forall hb) (int_vac T n hε) (ae_of_all _ fun z => by
        have k1 := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atBot).comp (h3 (z 0))
        have k2 := (Real.continuous_sin.tendsto (-(π / 2))).comp k1
        rw [Real.sin_neg, Real.sin_pi_div_two] at k2
        exact k2.mul_const _)
    rwa [integral_const_mul, mass_vac, mul_one] at k
  have lb : Tendsto Φ atBot (𝓝 1) := by
    have k := tendsto_integral_filter_of_dominated_convergence (l := atBot) (μ := muN (n + 1)) (f := fun z => 1 * ‖vac T (n + 1) hε z‖ ^ 2)
      (fun z => ‖vac T (n + 1) hε z‖ ^ 2) (Eventually.of_forall hm) (Eventually.of_forall hb) (int_vac T n hε) (ae_of_all _ fun z => by
        have k1 := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp (h4 (z 0))
        have k2 := (Real.continuous_sin.tendsto (π / 2)).comp k1
        rw [Real.sin_pi_div_two] at k2
        exact k2.mul_const _)
    rwa [integral_const_mul, mass_vac, mul_one] at k
  obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hc ((lt.eventually (gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))).exists.imp fun _ h => h.le)
    ((lb.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).exists.imp fun _ h => h.le)
  exact ⟨s, hs⟩

/-- **Where the gap is large every point is nearly still**: a function of one point with slopes at most `C` whose sine has mean `0` in the lowest state has a sine of mean square at
most `2 C²/gap`. -/
theorem spread_le {a : ℂ → ℝ} (ha : ContDiffOn ℝ 1 a upper) {C : ℝ} (hC : ∀ z : ℍ, |z.im * fderiv ℝ a z 1| ≤ C ∧ |z.im * fderiv ℝ a z Complex.I| ≤ C)
    (h0 : ∫ z, Real.sin (a (z 0)) * ‖vac T (n + 1) hε z‖ ^ 2 ∂muN (n + 1) = 0) (i : Fin (n + 1)) :
    gapN T n ε * ∫ z, Real.sin (a (z i)) ^ 2 * ‖vac T (n + 1) hε z‖ ^ 2 ∂muN (n + 1) ≤ 2 * C ^ 2 := by
  have hac : Continuous fun w : ℍ => a w := ha.continuousOn.comp_continuous continuous_coe fun z => z.im_pos
  obtain ⟨Cs, Sn, -, h2, h3⟩ := cut_ops T n ha hC i
  obtain ⟨q, e1, e2⟩ := enN_vac T n hε
  have k1 := h3 ε q
  rw [e2, e1, norm_vac] at k1
  have k2 := enN_nonneg T n hε (Cs q)
  have k3 := gap_le_enN T n hε (Sn q)
  have hs := h2 q
  rw [e1] at hs
  have hi : ⟪vac T (n + 1) hε, embN (n + 1) (Sn q)⟫_ℂ = 0 := by
    have k4 := law_eq T n hε (f := fun w => Real.sin (a w)) (Real.continuous_sin.comp hac) i
    rw [L2.inner_def]
    rw [h0] at k4
    refine Eq.trans (integral_congr_ae ?_) ((integral_complex_ofReal (f := fun z : Fin (n + 1) → ℍ => Real.sin (a (z i)) * ‖vac T (n + 1) hε z‖ ^ 2)).trans (by
      rw [k4, Complex.ofReal_zero]))
    filter_upwards [hs] with z hz
    rw [hz, RCLike.inner_apply]
    have := Complex.conj_mul' (vac T (n + 1) hε z)
    push_cast
    rw [← this]
    ring
  have hn : ‖embN (n + 1) (Sn q)‖ ^ 2 = ∫ z, Real.sin (a (z i)) ^ 2 * ‖vac T (n + 1) hε z‖ ^ 2 ∂muN (n + 1) := by
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [hs] with z hz
    rw [hz, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hi, zero_smul, sub_zero, hn] at k3
  linarith

end law

/-! ## 2. Where the gap is large, a function with all the points in one small disc has little energy above the lowest one -/

/-- **Three quarters of the law have all the points in one disc**, once the gap is `1638416 (n + 1)`: the weight left by the cut, in the frame of the two centres. -/
theorem mass_ge {ε : ℝ} (hε : 0 ≤ ε) {θ : ℂ → ℝ} (hθc : Continuous θ) (h0 : ∀ ζ, ‖ζ - Complex.I‖ ≤ 1 / 64 → θ ζ = 0)
    (hG : 1638416 * ((n : ℝ) + 1) ≤ gapN T n ε) : ∃ μ p : ℝ,
    3 / 4 ≤ ∫ z, (∏ i, Real.cos (θ (fr (Real.exp (-μ)) (-p * Real.exp (-μ)) (z i)))) ^ 2 * ‖vac T (n + 1) hε z‖ ^ 2 ∂muN (n + 1) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hGp : 0 < gapN T n ε := gapN_pos T n hε
  -- the two centres
  obtain ⟨μ, hμ⟩ := exists_centre T n hε (fun s z => Real.log z.im - s)
    (fun s => (continuous_im.log fun z => z.im_pos.ne').sub continuous_const) (fun z => continuous_const.sub continuous_id)
    (fun z => tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot) (fun z => tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop)
  obtain ⟨p, hp⟩ := exists_centre T n hε (fun s z => (z.re - s) * z.im⁻¹)
    (fun s => (continuous_re.sub continuous_const).mul (continuous_im.inv₀ fun z => z.im_pos.ne')) (fun z => (continuous_const.sub continuous_id).mul continuous_const)
    (fun z => (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot).atBot_mul_const (inv_pos.2 z.im_pos))
    (fun z => (tendsto_atTop_add_const_left _ _ tendsto_neg_atBot_atTop).atTop_mul_const (inv_pos.2 z.im_pos))
  refine ⟨μ, p, ?_⟩
  set a := Real.exp (-μ)
  set b := -p * Real.exp (-μ)
  set w : (Fin (n + 1) → ℍ) → ℝ := fun z => ‖vac T (n + 1) hε z‖ ^ 2 with hw
  have ch : Continuous fun z : ℍ => Real.sin (Real.arctan (Real.log z.im - μ)) :=
    Real.continuous_sin.comp (Real.continuous_arctan.comp ((continuous_im.log fun z => z.im_pos.ne').sub continuous_const))
  have cs : Continuous fun z : ℍ => Real.sin (Real.arctan ((z.re - p) * z.im⁻¹)) :=
    Real.continuous_sin.comp (Real.continuous_arctan.comp ((continuous_re.sub continuous_const).mul (continuous_im.inv₀ fun z => z.im_pos.ne')))
  have cθ : Continuous fun z : ℍ => θ (fr a b z) := hθc.comp ((contDiff_fr a b (m := 0)).continuous.comp continuous_coe)
  have b1 : ∀ x : ℝ, |Real.sin x ^ 2| ≤ 1 := fun x => by rw [abs_of_nonneg (sq_nonneg _)]; exact Real.sin_sq_le_one x
  have i1 : ∀ i, Integrable (fun z : Fin (n + 1) → ℍ => Real.sin (Real.arctan (Real.log (z i).im - μ)) ^ 2 * w z) (muN (n + 1)) := fun i =>
    int_mul_vac T n hε (f := fun z => Real.sin (Real.arctan (Real.log (z i).im - μ)) ^ 2) ((ch.comp (continuous_apply i)).pow 2) fun z => b1 _
  have i2 : ∀ i, Integrable (fun z : Fin (n + 1) → ℍ => Real.sin (Real.arctan (((z i).re - p) * (z i).im⁻¹)) ^ 2 * w z) (muN (n + 1)) := fun i =>
    int_mul_vac T n hε (f := fun z => Real.sin (Real.arctan (((z i).re - p) * (z i).im⁻¹)) ^ 2) ((cs.comp (continuous_apply i)).pow 2) fun z => b1 _
  have k1 := fun i => spread_le T n hε (height_slope μ).1 (height_slope μ).2 hμ i
  have k2 := fun i => spread_le T n hε (side_slope p).1 (side_slope p).2 hp i
  -- the pointwise bound
  have hpt : ∀ z : Fin (n + 1) → ℍ, w z - ∑ i, 102401 * (Real.sin (Real.arctan (Real.log (z i).im - μ)) ^ 2 * w z +
      Real.sin (Real.arctan (((z i).re - p) * (z i).im⁻¹)) ^ 2 * w z) ≤ (∏ i, Real.cos (θ (fr a b (z i)))) ^ 2 * w z := fun z => by
    have hw0 : 0 ≤ w z := sq_nonneg _
    have j1 := one_sub_sum_le Finset.univ (fun i => Real.sin (θ (fr a b (z i))) ^ 2) (fun i => sq_nonneg _) fun i => Real.sin_sq_le_one _
    have j2 : ∏ i, (1 - Real.sin (θ (fr a b (z i))) ^ 2) = (∏ i, Real.cos (θ (fr a b (z i)))) ^ 2 := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun i _ => (Real.cos_sq' _).symm
    rw [j2] at j1
    have j3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => cut_small h0 μ p (z i)
    have j4 := mul_le_mul_of_nonneg_right ((sub_le_sub_left j3 1).trans j1) hw0
    refine le_trans (le_of_eq ?_) j4
    rw [sub_mul, one_mul, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have i3 : Integrable (fun z => (∏ i, Real.cos (θ (fr a b (z i)))) ^ 2 * w z) (muN (n + 1)) :=
    int_mul_vac T n hε (f := fun z => (∏ i, Real.cos (θ (fr a b (z i)))) ^ 2)
      ((continuous_finsetProd _ fun i _ => Real.continuous_cos.comp (cθ.comp (continuous_apply i))).pow 2) fun z => by
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs, Finset.abs_prod]
        exact pow_le_one₀ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (Finset.prod_le_one (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_cos_le_one _)
  have i4 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), Integrable (fun z : Fin (n + 1) → ℍ => 102401 * (Real.sin (Real.arctan (Real.log (z i).im - μ)) ^ 2 * w z +
      Real.sin (Real.arctan (((z i).re - p) * (z i).im⁻¹)) ^ 2 * w z)) (muN (n + 1)) := fun i _ => ((i1 i).add (i2 i)).const_mul _
  have k3 := integral_mono ((int_vac T n hε).sub (integrable_finsetSum _ i4)) i3 hpt
  have k4 : ∫ z, (w z - ∑ i, 102401 * (Real.sin (Real.arctan (Real.log (z i).im - μ)) ^ 2 * w z +
      Real.sin (Real.arctan (((z i).re - p) * (z i).im⁻¹)) ^ 2 * w z)) ∂muN (n + 1) = 1 - ∑ i : Fin (n + 1), 102401 *
        (∫ z, Real.sin (Real.arctan (Real.log (z i).im - μ)) ^ 2 * w z ∂muN (n + 1) + ∫ z, Real.sin (Real.arctan (((z i).re - p) * (z i).im⁻¹)) ^ 2 * w z ∂muN (n + 1)) := by
    rw [integral_sub (int_vac T n hε) (integrable_finsetSum _ i4), mass_vac, integral_finsetSum _ i4]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul, integral_add (i1 i) (i2 i)]
  have k5 : ∀ i ∈ (Finset.univ : Finset (Fin (n + 1))), 102401 * (∫ z, Real.sin (Real.arctan (Real.log (z i).im - μ)) ^ 2 * w z ∂muN (n + 1) +
      ∫ z, Real.sin (Real.arctan (((z i).re - p) * (z i).im⁻¹)) ^ 2 * w z ∂muN (n + 1)) ≤ 1 / (4 * ((n : ℝ) + 1)) := fun i _ => by
    have q1 := k1 i
    have q2 := k2 i
    have q3 : gapN T n ε * (∫ z, Real.sin (Real.arctan (Real.log (z i).im - μ)) ^ 2 * w z ∂muN (n + 1) +
        ∫ z, Real.sin (Real.arctan (((z i).re - p) * (z i).im⁻¹)) ^ 2 * w z ∂muN (n + 1)) ≤ 4 := by
      rw [mul_add]
      refine (add_le_add q1 q2).trans (by norm_num)
    set X := ∫ z, Real.sin (Real.arctan (Real.log (z i).im - μ)) ^ 2 * w z ∂muN (n + 1) +
        ∫ z, Real.sin (Real.arctan (((z i).re - p) * (z i).im⁻¹)) ^ 2 * w z ∂muN (n + 1) with hX
    have q4 : 0 ≤ X := add_nonneg (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (integral_nonneg fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have q5 := (mul_le_mul_of_nonneg_right hG q4).trans q3
    rw [le_div_iff₀ (by positivity)]
    linarith
  have k6 := Finset.sum_le_sum k5
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at k6
  have k7 : ((n + 1 : ℕ) : ℝ) * (1 / (4 * ((n : ℝ) + 1))) = 1 / 4 := by push_cast; field_simp
  rw [k7] at k6
  have k8 := k4.symm.trans_le k3
  linarith

/-- **Where the gap is large there is a function of the core with all the points in one small disc**, energy above the lowest one at most `2 C² (n + 1) + 1`, `C` the slope of the cut, and at least
half of the norm. The bound does not depend on the coupling; where the disc is does. -/
theorem exists_local {ε : ℝ} (hε : 0 ≤ ε) {θ : ℂ → ℝ} {C : ℝ} (hθ : ContDiff ℝ 2 θ) (h0 : ∀ ζ, ‖ζ - Complex.I‖ ≤ 1 / 64 → θ ζ = 0)
    (h1 : ∀ ζ, 1 / 32 ≤ ‖ζ - Complex.I‖ → θ ζ = π / 2) (hC : ∀ ζ v, ‖v‖ = 1 → |ζ.im * fderiv ℝ θ ζ v| ≤ C)
    (hG : 1638416 * ((n : ℝ) + 1) ≤ gapN T n ε) : ∃ (a b : ℝ) (f : Core (n + 1)), 0 < a ∧ ContDiff ℝ 2 f.1 ∧ (∀ ζ, ζ ∉ disc (n + 1) a b → f.1 ζ = 0) ∧
      enN T n ε (toQ f) ≤ ((n : ℝ) + 1) * (2 * C ^ 2) + 1 ∧ 1 / 2 ≤ ‖cv none f‖ ^ 2 := by
  obtain ⟨μ, p, hmass⟩ := mass_ge T n hε hθ.continuous h0 hG
  set a := Real.exp (-μ) with ha
  set b := -p * Real.exp (-μ) with hb
  have ha0 : 0 < a := Real.exp_pos _
  have cθ : ContDiff ℝ 2 fun ζ => θ (fr a b ζ) := hθ.comp (contDiff_fr a b)
  obtain ⟨M, m1, m2⟩ := cut_all T n (a := fun ζ => θ (fr a b ζ)) (cθ.of_le (by norm_num)).contDiffOn
    (fun z => ⟨fr_slope hθ hC a b z (by simp), fr_slope hθ hC a b z (by simp)⟩) Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at m2
  push_cast at m2
  obtain ⟨q, e1, e2⟩ := enN_vac T n hε
  have r1 := m2 ε hε q
  rw [e2, e1, norm_vac, zero_add, one_pow, mul_one] at r1
  have r2 : 3 / 4 ≤ ‖embN (n + 1) (M q)‖ ^ 2 := by
    refine hmass.trans (le_of_eq ?_)
    rw [norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [m1 q] with z hz
    rw [hz, e1, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  -- a function of the core near the lowest state
  have hopen : IsOpen {u : QN (n + 1) | enN T n ε (M u) < ((n : ℝ) + 1) * (2 * C ^ 2) + 1 ∧ 1 / 2 < ‖embN (n + 1) (M u)‖ ^ 2} :=
    (isOpen_lt ((continuous_enN T n ε).comp M.continuous) continuous_const).inter
      (isOpen_lt continuous_const (((embN (n + 1)).continuous.comp M.continuous).norm.pow 2))
  obtain ⟨F, hF1, hF2⟩ := (dense_toQ (N := n + 1)).exists_mem_open hopen ⟨q, by linarith, by linarith⟩
  -- the function cut off
  let χ : (Fin (n + 1) → ℂ) → ℝ := fun ζ => ∏ i, Real.cos (θ (fr a b (ζ i)))
  have cχ : ContDiff ℝ 2 χ := contDiff_prod fun i _ => Real.contDiff_cos.comp (cθ.comp (contDiff_apply ℝ ℂ i))
  let f : (Fin (n + 1) → ℂ) → ℂ := fun ζ => (χ ζ : ℂ) * F.1 ζ
  have hoff : ∀ ζ, ζ ∉ disc (n + 1) a b → f ζ = 0 := fun ζ hζ => by
    obtain ⟨i, hi⟩ := not_forall.1 hζ
    have : χ ζ = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [h1 _ (not_le.1 hi).le, Real.cos_pi_div_two])
    show (χ ζ : ℂ) * F.1 ζ = 0
    rw [this, Complex.ofReal_zero, zero_mul]
  have hKc := isCompact_disc (n + 1) b ha0
  have hKu : disc (n + 1) a b ⊆ upN (n + 1) := fun ζ h i => disc_im ha0 h i
  have cf : ContDiff ℝ 2 f := contDiff_iff_contDiffAt.2 fun ζ => by
    by_cases hζ : ζ ∈ upN (n + 1)
    · exact (Complex.ofRealCLM.contDiff.comp cχ).contDiffAt.mul ((IsCore.smooth F.2).contDiffAt (isOpen_upN.mem_nhds hζ))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hKc.isClosed.isOpen_compl.mem_nhds fun h => hζ (hKu h)] with ξ hξ using hoff ξ hξ
  have hcore : IsCore f := isCore_of_off cf hKc hKu hoff fun i z hz x y k1 k2 k3 k4 k5 => by
    show (χ _ : ℂ) * sl F.1 (cz z) i _ = 0
    rw [IsCore.walls F.2 i z hz x y k1 k2 k3 k4 k5, mul_zero]
  have hM : M (toQ F) = toQ ⟨f, hcore⟩ := embN_injective (Lp.ext (by
    have k1 : (embN (n + 1) (toQ ⟨f, hcore⟩) : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] comp f none := cv_ae none ⟨f, hcore⟩
    have k2 : (embN (n + 1) (toQ F) : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] comp F.1 none := cv_ae none F
    filter_upwards [m1 (toQ F), k1, k2] with z a1 a2 a3
    rw [a1, a2, a3]
    rfl))
  rw [hM] at hF1 hF2
  exact ⟨a, b, ⟨f, hcore⟩, ha0, cf, hoff, hF1.le, hF2.le⟩

/-! ## 3. Two places -/

/-- **The same state at a place of the table that we choose**: around `β + 2i`, with at most one more unit of energy and at least a quarter of the norm. -/
theorem exists_placed {ε : ℝ} (hε : 0 ≤ ε) {a b : ℝ} (ha : 0 < a) (f : Core (n + 1)) (cf : ContDiff ℝ 2 f.1) (hoff : ∀ ζ, ζ ∉ disc (n + 1) a b → f.1 ζ = 0)
    (hf : 1 / 2 ≤ ‖cv none f‖ ^ 2) {β : ℝ} (hβ1 : 1 / 8 ≤ β) (hβ2 : β ≤ 3 / 8) : ∃ Q : Core (n + 1),
      (∀ ζ, Q.1 ζ ≠ 0 → |(ζ 0).re - β| ≤ 1 / 16) ∧ enN T n ε (toQ Q) ≤ enN T n ε (toQ f) + 1 ∧ 1 / 4 ≤ ‖cv none Q‖ ^ 2 := by
  set lam := lamN T (n + 1) 0 ε with hlam
  have hl0 : 0 ≤ lam := le_trans (by positivity) (lamN_lower_bound T (n + 1) hε 0)
  set M : ℝ := (measureUnivNNReal (muN (n + 1)) : ℝ) ^ (2 : ENNReal).toReal⁻¹ with hM
  have hM0 : 0 ≤ M := by positivity
  set r := ‖cv none f‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  set D := 32 * (M + 1) * (r + 1) * (lam + 1) with hD
  have hD0 : 0 < D := by positivity
  obtain ⟨P, cP, Pc, Ps, hP⟩ := off_walls ha f cf hoff (inv_pos.2 hD0)
  -- the change of the norm
  have hd : ‖cv none f - cv none P‖ ≤ M * (4 * D⁻¹) := Lp.norm_le_of_ae_bound (by positivity) (by
    filter_upwards [Lp.coeFn_sub (cv none f) (cv none P), cv_ae none f, cv_ae none P, hP] with z h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, h3, norm_sub_rev]
    exact h4.2)
  have hcv : ∀ k, ‖cv k P‖ ≤ ‖cv k f‖ := fun k => Lp.norm_le_norm_of_ae_le (by
    filter_upwards [cv_ae k f, cv_ae k P, hP] with z h2 h3 h4
    rw [h2, h3]; exact h4.1 k)
  have hrP : r - M * (4 * D⁻¹) ≤ ‖cv none P‖ := by
    have := norm_sub_norm_le (cv none f) (cv none P)
    linarith
  have hPr : ‖cv none P‖ ≤ r := hcv none
  have hsm : (lam + 1) * (2 * r * (M * (4 * D⁻¹))) ≤ 1 / 4 := by
    have e : (lam + 1) * (2 * r * (M * (4 * D⁻¹))) = (r / (r + 1)) * (M / (M + 1)) * (1 / 4) := by rw [hD]; field_simp; ring
    rw [e]
    have k1 : r / (r + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have k2 : M / (M + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have k3 := mul_le_one₀ k1 (by positivity) k2
    linarith
  have hsq : r ^ 2 - 2 * r * (M * (4 * D⁻¹)) ≤ ‖cv none P‖ ^ 2 := by
    have : 0 ≤ M * (4 * D⁻¹) := by positivity
    nlinarith [norm_nonneg (cv none P)]
  have hX : 0 ≤ 2 * r * (M * (4 * D⁻¹)) := by positivity
  -- the energy
  have hen : energyN (n + 1) ε (toQ P) ≤ energyN (n + 1) ε (toQ f) := by
    rw [energyN, energyN]
    refine add_le_add (Finset.sum_le_sum fun i _ => ?_) (mul_le_mul_of_nonneg_left ?_ hε)
    · rw [toQ_apply, toQ_apply, toQ_apply, toQ_apply]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hcv _) 2) (pow_le_pow_left₀ (norm_nonneg _) (hcv _) 2)
    · refine integral_mono_ae (integrable_coupling _) (integrable_coupling _) ?_
      have e1 : (embN (n + 1) (toQ P) : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] comp P.1 none := cv_ae none P
      have e2 : (embN (n + 1) (toQ f) : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] comp f.1 none := cv_ae none f
      filter_upwards [e1, e2, hP] with z h2 h3 h4
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h4.1 none) 2) (coupling_nonneg _ z)
  -- the place
  have hat : 0 < (2 * a)⁻¹ := by positivity
  have hfr : ∀ w : ℂ, fr a b (fr (2 * a)⁻¹ ((-β / 2 - b) / a) w) = (w - β) / 2 := fun w => by
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    simp only [fr]; push_cast; field_simp; ring
  have hnear : ∀ ζ : Fin (n + 1) → ℂ, frN (2 * a)⁻¹ ((-β / 2 - b) / a) ζ ∈ tsupport P.1 → ∀ i, |(ζ i).re - β| ≤ 1 / 16 ∧ |(ζ i).im - 2| ≤ 1 / 16 := fun ζ hζ i => by
    have h1 := (Ps hζ).2 i
    rw [frN, hfr] at h1
    have h2 := (Complex.abs_re_le_norm _).trans h1
    have h3 := (Complex.abs_im_le_norm _).trans h1
    have e1 : ((ζ i - β) / 2 - Complex.I).re = ((ζ i).re - β) / 2 := by
      rw [show (ζ i - β) / 2 - Complex.I = ((1 / 2 : ℝ) : ℂ) * (ζ i - β) - Complex.I by push_cast; ring, Complex.sub_re, Complex.re_ofReal_mul]
      simp; ring
    have e2 : ((ζ i - β) / 2 - Complex.I).im = ((ζ i).im - 2) / 2 := by
      rw [show (ζ i - β) / 2 - Complex.I = ((1 / 2 : ℝ) : ℂ) * (ζ i - β) - Complex.I by push_cast; ring, Complex.sub_im, Complex.im_ofReal_mul]
      simp; ring
    rw [e1, abs_div, abs_two] at h2
    rw [e2, abs_div, abs_two] at h3
    constructor <;> linarith
  obtain ⟨Q, Q1, Q2, Q3⟩ := moved hat P cP Pc (Ps.trans inter_subset_left) fun ζ hζ i => by
    obtain ⟨h1, h2⟩ := hnear ζ hζ i
    rw [abs_le] at h1 h2
    refine ⟨by linarith, by linarith, ?_, by linarith⟩
    rw [Complex.normSq_apply]
    nlinarith [mul_self_nonneg (ζ i).re]
  refine ⟨Q, fun ζ h => (hnear ζ (Q1 ζ h) 0).1, ?_, ?_⟩
  · have e1 : ‖embN (n + 1) (toQ Q)‖ ^ 2 = ‖cv none P‖ ^ 2 := Q2 none
    have e2 : ‖embN (n + 1) (toQ f)‖ ^ 2 = r ^ 2 := rfl
    rw [enN, enN, Q3, e1, e2, ← hlam]
    have k1 := mul_le_mul_of_nonneg_left hsq hl0
    have k2 : lam * (2 * r * (M * (4 * D⁻¹))) ≤ (lam + 1) * (2 * r * (M * (4 * D⁻¹))) := mul_le_mul_of_nonneg_right (by linarith) hX
    linarith
  · rw [Q2 none]
    have k2 : 1 * (2 * r * (M * (4 * D⁻¹))) ≤ (lam + 1) * (2 * r * (M * (4 * D⁻¹))) := mul_le_mul_of_nonneg_right (by linarith) hX
    linarith

/-! ## 4. The gap -/

/-- **Two orthogonal states with little energy above the lowest one bound the gap**: at most one of them is the lowest state. -/
theorem gap_le_of_two {ε : ℝ} (hε : 0 ≤ ε) {p q : QN (n + 1)} {B : ℝ} (hp : enN T n ε p ≤ B) (hq : enN T n ε q ≤ B) (np : 1 / 4 ≤ ‖embN (n + 1) p‖ ^ 2)
    (nq : 1 / 4 ≤ ‖embN (n + 1) q‖ ^ 2) (h0 : ⟪embN (n + 1) p, embN (n + 1) q⟫_ℂ = 0) : gapN T n ε ≤ 8 * B := by
  set v := vac T (n + 1) hε with hv
  have hvn : ‖v‖ = 1 := norm_vac _ _ _
  have hG := (gapN_pos T n hε).le
  -- the distance to the line of the lowest state
  have dist : ∀ x : HN (n + 1), ‖x - ⟪v, x⟫_ℂ • v‖ ^ 2 = ‖x‖ ^ 2 - ‖⟪v, x⟫_ℂ‖ ^ 2 := fun x => by
    have h1 : ⟪x - ⟪v, x⟫_ℂ • v, ⟪v, x⟫_ℂ • v⟫_ℂ = 0 := by
      rw [inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hvn, ← inner_conj_symm x v]
      simp
      ring
    have h2 := @norm_add_sq ℂ _ _ _ _ (x - ⟪v, x⟫_ℂ • v) (⟪v, x⟫_ℂ • v)
    rw [sub_add_cancel, h1, norm_smul, hvn, mul_one, map_zero, mul_zero, add_zero] at h2
    linarith
  -- Bessel for the two states
  have bessel : ‖⟪v, embN (n + 1) p⟫_ℂ‖ ^ 2 / ‖embN (n + 1) p‖ ^ 2 + ‖⟪v, embN (n + 1) q⟫_ℂ‖ ^ 2 / ‖embN (n + 1) q‖ ^ 2 ≤ 1 := by
    set x := embN (n + 1) p
    set y := embN (n + 1) q
    have hx : ‖x‖ ≠ 0 := fun h => by rw [h] at np; norm_num at np
    have hy : ‖y‖ ≠ 0 := fun h => by rw [h] at nq; norm_num at nq
    have ho : Orthonormal ℂ ![((‖x‖⁻¹ : ℝ) : ℂ) • x, ((‖y‖⁻¹ : ℝ) : ℂ) • y] := by
      rw [orthonormal_vecCons_iff]
      refine ⟨?_, fun i => ?_, ?_⟩
      · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ hx]
      · fin_cases i
        simp [inner_smul_left, inner_smul_right, h0]
      · refine ⟨fun i => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
        fin_cases i
        simp [norm_smul, inv_mul_cancel₀ hy]
    have h := ho.sum_inner_products_le (s := Finset.univ) v
    rw [Fin.sum_univ_two, hvn, one_pow] at h
    refine le_trans (le_of_eq ?_) h
    have e : ∀ w : HN (n + 1), ‖⟪((‖w‖⁻¹ : ℝ) : ℂ) • w, v⟫_ℂ‖ ^ 2 = ‖⟪v, w⟫_ℂ‖ ^ 2 / ‖w‖ ^ 2 := fun w => by
      rw [inner_smul_left, norm_mul, Complex.conj_ofReal, Complex.norm_real, norm_inv, norm_norm, norm_inner_symm, mul_pow, inv_pow, div_eq_inv_mul]
    rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, e, e]
  have one : ∀ r : QN (n + 1), enN T n ε r ≤ B → 1 / 4 ≤ ‖embN (n + 1) r‖ ^ 2 →
      gapN T n ε * (1 - ‖⟪v, embN (n + 1) r⟫_ℂ‖ ^ 2 / ‖embN (n + 1) r‖ ^ 2) ≤ 4 * B := fun r hr nr => by
    have k1 := (gap_le_enN T n hε r).trans hr
    rw [dist] at k1
    have hpos : 0 < ‖embN (n + 1) r‖ ^ 2 := by linarith
    have hB : 0 ≤ B := (enN_nonneg T n hε r).trans hr
    have e : gapN T n ε * (1 - ‖⟪v, embN (n + 1) r⟫_ℂ‖ ^ 2 / ‖embN (n + 1) r‖ ^ 2) =
        gapN T n ε * (‖embN (n + 1) r‖ ^ 2 - ‖⟪v, embN (n + 1) r⟫_ℂ‖ ^ 2) / ‖embN (n + 1) r‖ ^ 2 := by rw [one_sub_div hpos.ne', mul_div_assoc]
    rw [e, div_le_iff₀ hpos]
    refine k1.trans ?_
    nlinarith
  have a1 := one p hp np
  have a2 := one q hq nq
  have a3 := mul_le_mul_of_nonneg_left bessel hG
  linarith

/-- **The gap is at most a multiple of the number of points**, one multiple for every coupling, every number of points and every wave system. -/
theorem gap_le_points : ∃ K : ℝ, ∀ {κ : Type*} (T : WaveSystem κ) (n : ℕ) {ε : ℝ}, 0 ≤ ε → gapN T n ε ≤ K * ((n : ℝ) + 1) := by
  obtain ⟨θ, C, h1, h2, h3, h4⟩ := exists_cut
  refine ⟨1638416 + (16 * C ^ 2 + 16), fun {κ} T n ε hε => ?_⟩
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hC : 0 ≤ C ^ 2 := sq_nonneg C
  rw [add_mul]
  rcases le_total (gapN T n ε) (1638416 * ((n : ℝ) + 1)) with h | h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨a, b, f, ha, cf, hoff, e1, e2⟩ := exists_local T n hε h1 h2 h3 h4 h
  obtain ⟨P, P1, P2, P3⟩ := exists_placed T n hε ha f cf hoff e2 (β := 1 / 8) (by norm_num) (by norm_num)
  obtain ⟨Q, Q1, Q2, Q3⟩ := exists_placed T n hε ha f cf hoff e2 (β := 3 / 8) (by norm_num) (by norm_num)
  refine (gap_le_of_two T n hε (p := toQ P) (q := toQ Q) (B := ((n : ℝ) + 1) * (2 * C ^ 2) + 2) (by linarith) (by linarith) P3 Q3 ?_).trans (by nlinarith)
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  have k1 : (embN (n + 1) (toQ P) : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] comp P.1 none := cv_ae none P
  have k2 : (embN (n + 1) (toQ Q) : (Fin (n + 1) → ℍ) → ℂ) =ᵐ[muN (n + 1)] comp Q.1 none := cv_ae none Q
  filter_upwards [k1, k2] with z a1 a2
  rw [a1, a2, Pi.zero_apply, RCLike.inner_apply]
  show Q.1 (cz z) * conj (P.1 (cz z)) = 0
  by_cases hp : P.1 (cz z) = 0
  · rw [hp, map_zero, mul_zero]
  by_cases hq : Q.1 (cz z) = 0
  · rw [hq, zero_mul]
  have j1 := (abs_le.1 (P1 _ hp)).2
  have j2 := (abs_le.1 (Q1 _ hq)).1
  linarith

end two

/-- **The gap of `n + 1` points tied in a ring is bounded at every coupling**: however stiff the springs, the first level above the lowest one stays within `C` of it. -/
theorem gap_bounded {κ : Type*} (T : WaveSystem κ) (n : ℕ) : ∃ C : ℝ, ∀ ε : ℝ, 0 ≤ ε → gapN T n ε ≤ C := by
  obtain ⟨K, hK⟩ := gap_le_points
  exact ⟨K * ((n : ℝ) + 1), fun ε hε => hK T n hε⟩

/-- **The gap does not go up with the vibrations**: divided by `√ε` it tends to `0` as the stiffness `ε` goes to infinity. -/
theorem gap_over_sqrt {κ : Type*} (T : WaveSystem κ) (n : ℕ) : Tendsto (fun ε : ℝ => gapN T n ε / √ε) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := gap_bounded T n
  have h1 : Tendsto (fun ε : ℝ => C / √ε) atTop (𝓝 0) := Real.tendsto_sqrt_atTop.const_div_atTop C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with ε hε using div_nonneg (gapN_pos T n hε).le (Real.sqrt_nonneg _)
  · filter_upwards [eventually_ge_atTop 0] with ε hε using div_le_div_of_nonneg_right (hC ε hε) (Real.sqrt_nonneg _)

end RH.StiffLattice

#print axioms RH.StiffLattice.gap_le_points
#print axioms RH.StiffLattice.gap_bounded
#print axioms RH.StiffLattice.gap_over_sqrt
