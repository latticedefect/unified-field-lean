import Vendor.Whole.Dec22.YangMillsTheta.GenusZeta
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.AsterismR35OneCycle.WilsonCharacters
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.GroupTheory.PresentedGroup

/-!
# `ζ(2g − 2)` is the density of the flat `SU(2)` connections on a surface of genus `g`

`RH.YangMillsTheta.tendsto_zero_area` finds `ζ(2g − 2)` as the zero-area limit of continuum `SU(2)` Yang–Mills in genus `g ≥ 2`.
Here the number is read on the connections themselves.

**The connections.** A connection on the closed surface of genus `g`, up to what its holonomies see, is `2g` elements
`(a₁, b₁, …, a_g, b_g)` of `SU(2)` (`Conn g`), with product Haar measure (`connHaar g`). Its curvature is the holonomy of the one face,
`hol g x = ∏ [aᵢ, bᵢ]`. It is flat when that is `1` (`flat g`), and the flat ones are the representations of the surface group
`⟨aᵢ, bᵢ | ∏ [aᵢ, bᵢ]⟩` in `SU(2)` (`flatEquivHom`).

**The lattice theory lives on them.** `surface_eq_integral`, `genusZ_eq_integral`: the partition function `genusZ β g n tw` of
`RH.YangMillsTheta` is the integral over `Conn g` of the disc amplitude at the curvature.

**The curvature has a continuous density** for `g ≥ 2` (`map_hol`): the law of `hol g` under Haar measure is
`density g W = ∑_k χ_k(W)/(k + 1)^(2g − 1)` times Haar measure. The proof uses the handle integral
`RH.YangMillsTheta.chiK_handle` through `surface_series`, the limit `W_k(β) → 1` of the Wilson weights, and that the Wilson weight
concentrates at `1` as `β → ∞` (`tendsto_peak`).

**The density at the flat connections is `ζ(2g − 2)`.**
* `tendsto_ratio`: the volume of the connections whose curvature is within `ε` of `W₀`, over the volume of the group elements within `ε`
  of `W₀`, tends to `density g W₀` as `ε → 0`. Within `ε` means `1 − ½ Re tr (U W₀⁻¹) < ε`, the Wilson action.
* **`flat_density`**: at `W₀ = 1` the limit is `ζ(2g − 2)`; `flat_density_two`: in genus two it is `π²/6`.
* `twisted_density`: at `W₀ = −1`, one unit of 't Hooft flux, it is `(1 − 2^(3 − 2g)) ζ(2g − 2)`.
* `near_flat`: every open set that contains the flat connections contains all the connections of action below `ε`, for small `ε`: the
  limit is read on arbitrarily small neighbourhoods of the flat connections and on nothing else.
* **`zeta_from_flat_connections`**: these together, with the zero-area limit of the gauge theory, which is the same number.

What is not here. The density is the total mass of the flat connections in the measure that Haar measure induces on the fibre over `1`. That
this mass is the symplectic volume of the moduli space of flat connections up to a constant (Witten), and that the moduli space is that of
stable bundles (Narasimhan–Seshadri), are not proved and not used.

Why it is here: the gauge side's `ζ(2g − 2)` is now a statement about representations of a surface group, which is the side of
Narasimhan–Seshadri that a slope-stability join would start from.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FlatConnections

open MeasureTheory Filter Topology StatementsV3 YMCentre.Toy2D RH.YangMillsTheta
open YMIRBasin.ConcreteHaar (negOne)
open YMCentre.Compactified (halfReTr)

/-! ## 1. Connections, curvature, and the flat ones -/

/-- The holonomies of a connection round the `2g` loops of the closed surface of genus `g`. -/
abbrev Conn (g : ℕ) : Type := Fin g → SUN 2 × SUN 2

/-- The commutator `a b a⁻¹ b⁻¹` of one handle. -/
def bracket (p : SUN 2 × SUN 2) : SUN 2 := p.1 * p.2 * p.1⁻¹ * p.2⁻¹

/-- The curvature: the holonomy `∏ [aᵢ, bᵢ]` round the one face of the surface. -/
def hol (g : ℕ) (x : Conn g) : SUN 2 := (List.ofFn fun i => bracket (x i)).prod

/-- The flat connections. -/
def flat (g : ℕ) : Set (Conn g) := {x | hol g x = 1}

theorem continuous_bracket : Continuous bracket :=
  ((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul continuous_snd.inv

theorem hol_zero (x : Conn 0) : hol 0 x = 1 := by simp [hol]

/-- The last handle multiplies the curvature on the right. -/
theorem hol_succ (g : ℕ) (x : Conn (g + 1)) :
    hol (g + 1) x = hol g (fun i => x i.castSucc) * bracket (x (Fin.last g)) := by
  unfold hol
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]

theorem continuous_hol : ∀ g, Continuous (hol g)
  | 0 => by
    rw [show hol 0 = fun _ => 1 from funext hol_zero]
    exact continuous_const
  | g + 1 => by
    rw [show hol (g + 1) = fun x => hol g (fun i => x i.castSucc) * bracket (x (Fin.last g)) from funext (hol_succ g)]
    exact ((continuous_hol g).comp (continuous_pi fun i => continuous_apply _)).mul
      (continuous_bracket.comp (continuous_apply _))

theorem isClosed_flat (g : ℕ) : IsClosed (flat g) := isClosed_eq (continuous_hol g) continuous_const

/-- The trivial connection is flat. -/
theorem one_mem_flat (g : ℕ) : (fun _ => (1, 1) : Conn g) ∈ flat g := by
  simp [flat, hol, bracket]

/-- The generators `aᵢ = (i, false)`, `bᵢ = (i, true)` of the surface group. -/
abbrev Gen (g : ℕ) : Type := Fin g × Bool

/-- The relator `∏ [aᵢ, bᵢ]`. -/
def relator (g : ℕ) : FreeGroup (Gen g) :=
  (List.ofFn fun i : Fin g => FreeGroup.of (i, false) * FreeGroup.of (i, true) * (FreeGroup.of (i, false))⁻¹ *
    (FreeGroup.of (i, true))⁻¹).prod

/-- The fundamental group of the closed surface of genus `g`. -/
abbrev SurfaceGroup (g : ℕ) : Type := PresentedGroup ({relator g} : Set (FreeGroup (Gen g)))

/-- The values of a connection on the generators. -/
def onGen {g : ℕ} (x : Conn g) (s : Gen g) : SUN 2 := if s.2 then (x s.1).2 else (x s.1).1

theorem lift_relator {g : ℕ} (x : Conn g) : FreeGroup.lift (onGen x) (relator g) = hol g x := by
  unfold relator hol
  rw [map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp [onGen, bracket]

/-- **The flat connections are the representations of the surface group** in `SU(2)`. -/
def flatEquivHom (g : ℕ) : flat g ≃ (SurfaceGroup g →* SUN 2) where
  toFun x := PresentedGroup.toGroup (f := onGen x.1) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr, lift_relator]; exact x.2
  invFun φ := ⟨fun i => (φ (PresentedGroup.of (i, false)), φ (PresentedGroup.of (i, true))), by
    have h : hol g (fun i => (φ (PresentedGroup.of (i, false)), φ (PresentedGroup.of (i, true)))) =
        φ (PresentedGroup.mk _ (relator g)) := by
      rw [← lift_relator]
      have e : FreeGroup.lift (onGen fun i => (φ (PresentedGroup.of (i, false)), φ (PresentedGroup.of (i, true)))) =
          φ.comp (PresentedGroup.mk ({relator g} : Set (FreeGroup (Gen g)))) := by
        ext s
        obtain ⟨i, b⟩ := s
        cases b <;> simp [onGen, PresentedGroup.of]
      rw [e]; rfl
    show hol g _ = 1
    rw [h, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp [onGen]
  right_inv φ := by
    apply PresentedGroup.ext
    rintro ⟨i, b⟩
    cases b <;> simp [onGen]

/-! ## 2. Haar measure on the connections, and the lattice theory as an integral over them -/

/-- Product Haar measure on the `2g` holonomies. -/
def connHaar (g : ℕ) : Measure (Conn g) := Measure.pi fun _ => (sunHaar 2).prod (sunHaar 2)

instance (g : ℕ) : IsProbabilityMeasure (connHaar g) := by unfold connHaar; infer_instance

/-- One handle integrated last. -/
theorem integral_hol_succ (g : ℕ) {F : SUN 2 → ℝ} (hF : Continuous F) (W : SUN 2) :
    ∫ x, F (hol (g + 1) x * W) ∂connHaar (g + 1) =
      ∫ p, ∫ y, F (hol g y * (bracket p * W)) ∂connHaar g ∂(sunHaar 2).prod (sunHaar 2) := by
  have hm := measurePreserving_piFinSuccAbove (fun _ : Fin (g + 1) => (sunHaar 2).prod (sunHaar 2)) (Fin.last g)
  have hc : Continuous fun q : (SUN 2 × SUN 2) × Conn g => F (hol g q.2 * (bracket q.1 * W)) :=
    hF.comp (((continuous_hol g).comp continuous_snd).mul ((continuous_bracket.comp continuous_fst).mul continuous_const))
  have h1 := integral_prod (μ := (sunHaar 2).prod (sunHaar 2)) (ν := connHaar g) _ (integrable_of_continuous_of_compact _ hc)
  rw [← h1]
  have h2 := hm.integral_comp' (g := fun q : (SUN 2 × SUN 2) × Conn g => F (hol g q.2 * (bracket q.1 * W)))
  refine Eq.trans ?_ h2
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  show F (hol (g + 1) x * W) = F (hol g (fun j => x ((Fin.last g).succAbove j)) * (bracket (x (Fin.last g)) * W))
  simp only [Fin.succAbove_last]
  rw [hol_succ, mul_assoc]

theorem continuous_disc {β : ℝ} (hβ : 0 < β) (n : ℕ) : Continuous (disc β n) := (disc_series hβ n).continuous

/-- **A surface with one boundary loop is an integral over the connections**: the disc amplitude at the curvature. -/
theorem surface_eq_integral {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    ∀ (g : ℕ) (W : SUN 2), surface β g n W = ∫ x, disc β n (hol g x * W) ∂connHaar g
  | 0, W => by simp [hol_zero, surface]
  | g + 1, W => by
    rw [integral_hol_succ g (continuous_disc hβ n) W]
    show ∫ p : SUN 2 × SUN 2, surface β g n (p.1 * p.2 * p.1⁻¹ * p.2⁻¹ * W) ∂(sunHaar 2).prod (sunHaar 2) = _
    exact integral_congr_ae (ae_of_all _ fun p => surface_eq_integral hβ n g _)

/-- **The lattice partition function in genus `g` is an integral over the connections.** -/
theorem genusZ_eq_integral {β : ℝ} (hβ : 0 < β) (g n : ℕ) (tw : ZMod 2) :
    genusZ β g n tw = ∫ x, disc β n (hol g x * negOne ^ tw.val) ∂connHaar g := surface_eq_integral hβ n g _

/-! ## 3. The Wilson weight concentrates at the identity -/

/-- `½ Re tr U = 1` only at `U = 1`. -/
theorem halfReTr_lt_one {U : SUN 2} (hU : U ≠ 1) : halfReTr U < 1 := by
  refine lt_of_le_of_ne (abs_le.1 (abs_halfReTr_le U)).2 fun h => hU ?_
  have hM := Matrix.mem_unitaryGroup_iff.1 (Matrix.mem_specialUnitaryGroup_iff.1 U.2).1
  have h00 := congrArg Complex.re (congrFun (congrFun hM 0) 0)
  have h11 := congrArg Complex.re (congrFun (congrFun hM 1) 1)
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Complex.add_re, Complex.mul_re, RCLike.star_def, Complex.conj_re,
    Complex.conj_im, Matrix.one_apply_eq, Complex.one_re] at h00 h11
  have ht : (U.1 0 0).re + (U.1 1 1).re = 2 := by
    have : (Matrix.trace U.1).re / 2 = 1 := h
    rw [Matrix.trace_fin_two, Complex.add_re] at this
    linarith
  have a1 : (U.1 0 0).re = 1 := by
    nlinarith [sq_nonneg ((U.1 0 0).re - 1), sq_nonneg ((U.1 1 1).re - 1), sq_nonneg (U.1 0 0).im, sq_nonneg (U.1 0 1).re,
      sq_nonneg (U.1 0 1).im, sq_nonneg (U.1 1 1).im, sq_nonneg (U.1 1 0).re, sq_nonneg (U.1 1 0).im]
  have a2 : (U.1 1 1).re = 1 := by linarith
  rw [a1] at h00
  rw [a2] at h11
  have z1 : (U.1 0 0).im = 0 := by nlinarith [sq_nonneg (U.1 0 0).im, sq_nonneg (U.1 0 1).re, sq_nonneg (U.1 0 1).im]
  have z2 : (U.1 0 1).re = 0 := by nlinarith [sq_nonneg (U.1 0 0).im, sq_nonneg (U.1 0 1).re, sq_nonneg (U.1 0 1).im]
  have z3 : (U.1 0 1).im = 0 := by nlinarith [sq_nonneg (U.1 0 0).im, sq_nonneg (U.1 0 1).re, sq_nonneg (U.1 0 1).im]
  have z4 : (U.1 1 1).im = 0 := by nlinarith [sq_nonneg (U.1 1 1).im, sq_nonneg (U.1 1 0).re, sq_nonneg (U.1 1 0).im]
  have z5 : (U.1 1 0).re = 0 := by nlinarith [sq_nonneg (U.1 1 1).im, sq_nonneg (U.1 1 0).re, sq_nonneg (U.1 1 0).im]
  have z6 : (U.1 1 0).im = 0 := by nlinarith [sq_nonneg (U.1 1 1).im, sq_nonneg (U.1 1 0).re, sq_nonneg (U.1 1 0).im]
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [a1, a2, z1, z2, z3, z4, z5, z6]

theorem halfReTr_one : halfReTr (1 : SUN 2) = 1 := by simp [halfReTr]

instance : TopologicalSpace.MetrizableSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
  inferInstanceAs (TopologicalSpace.MetrizableSpace (Fin 2 → Fin 2 → ℂ))

/-- **The Wilson weight concentrates at the identity**: `∫ F w_n / Z_n → F(1)` for continuous `F`, as the coupling `n → ∞`. -/
theorem tendsto_peak {F : SUN 2 → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ => (∫ U, F U * plaqWeight n U ∂sunHaar 2) / Zβ n) atTop (𝓝 (F 1)) := by
  have hc : Continuous fun U : SUN 2 => Real.exp (halfReTr U) := Real.continuous_exp.comp continuous_halfReTr
  have h := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn (μ := sunHaar 2) (x₀ := (1 : SUN 2))
    (g := F) isCompact_univ hc.continuousOn
    (fun U _ hU => Real.exp_lt_exp.2 (by rw [halfReTr_one]; exact halfReTr_lt_one hU))
    (fun U _ => (Real.exp_pos _).le) (Real.exp_pos _) (by simp) hF.continuousOn
  refine h.congr fun n => ?_
  have e : ∀ U : SUN 2, Real.exp (halfReTr U) ^ n = plaqWeight n U := fun U => by
    rw [← Real.exp_nat_mul]; rfl
  simp only [Measure.restrict_univ, e, smul_eq_mul]
  rw [div_eq_inv_mul]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun U => mul_comm _ _)

/-! ## 4. The density of the curvature -/

/-- The coefficient of `χ_k` in the density of the curvature, `(k + 1)^(1 − 2g)`. -/
def coeff (g k : ℕ) : ℝ := ((k : ℝ) + 1) / ((k : ℝ) + 1) ^ (2 * g)

theorem coeff_nonneg (g k : ℕ) : 0 ≤ coeff g k := by unfold coeff; positivity

theorem coeff_mul_dim (g k : ℕ) : coeff g k * ((k : ℝ) + 1) = ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) := by
  rw [dim_euler, coeff]; ring

theorem norm_term_le (g k : ℕ) (W : SUN 2) : ‖coeff g k * chiK k W‖ ≤ ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (coeff_nonneg g k), ← coeff_mul_dim]
  exact mul_le_mul_of_nonneg_left (R35.abs_chiK_dimension k W) (coeff_nonneg g k)

theorem summable_dim {g : ℕ} (hg : 2 ≤ g) : Summable fun k : ℕ => ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  exact (summable_genus_rpow g (σ := 0) (by linarith)).congr fun k => by simp

/-- **The density of the curvature** with respect to Haar measure: `∑_k χ_k(W)/(k + 1)^(2g − 1)`. -/
def density (g : ℕ) (W : SUN 2) : ℝ := ∑' k, coeff g k * chiK k W

theorem hasSum_density {g : ℕ} (hg : 2 ≤ g) (W : SUN 2) : HasSum (fun k => coeff g k * chiK k W) (density g W) :=
  (Summable.of_norm_bounded (summable_dim hg) fun k => norm_term_le g k W).hasSum

theorem continuous_density {g : ℕ} (hg : 2 ≤ g) : Continuous (density g) :=
  continuous_tsum (fun k => continuous_const.mul (continuous_chiK k)) (summable_dim hg) fun k W => norm_term_le g k W

theorem density_inv (g : ℕ) (W : SUN 2) : density g W⁻¹ = density g W := by
  unfold density; simp only [chiK_inv]

/-- The curvature seen through a Wilson weight of coupling `n`: the one-plaquette surface over `Z_n`. -/
def smoothed (g n : ℕ) (W : SUN 2) : ℝ := surface n g 0 W / Zβ n

theorem smoothed_eq (g : ℕ) {n : ℕ} (hn : 0 < n) (W : SUN 2) :
    smoothed g n W = (∫ x, plaqWeight n (hol g x * W) ∂connHaar g) / Zβ n := by
  unfold smoothed
  rw [surface_eq_integral (by exact_mod_cast hn) 0 g W]; rfl

theorem hasSum_smoothed (g : ℕ) {n : ℕ} (hn : 0 < n) (W : SUN 2) :
    HasSum (fun k => weight k n * (coeff g k * chiK k W)) (smoothed g n W) := by
  have hβ : (0 : ℝ) < n := by exact_mod_cast hn
  refine (((surface_series hβ 0 g).hasSum W).div_const (Zβ n)).congr_fun fun k => ?_
  have hZ := (Zβ_pos (n : ℝ)).ne'
  rw [← kappa_eq_weight hβ, coeff]
  field_simp
  ring

theorem weight_le_one (k : ℕ) {x : ℝ} (hx : 0 < x) : weight k x ≤ 1 := by
  refine (weight_le_pow k hx).trans (pow_le_one₀ (weight_pos 1 hx).le ?_)
  rw [weight_one hx]; exact (RH.WilsonBessel.mR_lt_one hx).le

theorem norm_weight_term_le (g k : ℕ) {n : ℕ} (hn : 0 < n) (W : SUN 2) :
    ‖weight k n * (coeff g k * chiK k W)‖ ≤ ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) := by
  have hβ : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (weight_pos k hβ)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one k hβ)).trans (norm_term_le g k W)

theorem norm_smoothed_le {g : ℕ} (hg : 2 ≤ g) {n : ℕ} (hn : 0 < n) (W : SUN 2) :
    ‖smoothed g n W‖ ≤ ∑' k : ℕ, ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ)) := by
  rw [← (hasSum_smoothed g hn W).tsum_eq]
  exact tsum_of_norm_bounded (summable_dim hg).hasSum fun k => norm_weight_term_le g k hn W

/-- As the coupling grows the smoothed curvature tends to the density. -/
theorem tendsto_smoothed {g : ℕ} (hg : 2 ≤ g) (W : SUN 2) : Tendsto (fun n => smoothed g n W) atTop (𝓝 (density g W)) := by
  have h : Tendsto (fun n : ℕ => ∑' k, weight k n * (coeff g k * chiK k W)) atTop (𝓝 (∑' k, coeff g k * chiK k W)) := by
    refine tendsto_tsum_of_dominated_convergence (summable_dim hg) (fun k => ?_) ?_
    · have hw := (tendsto_one_of_rate (tendsto_weight k)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using hw.mul_const (coeff g k * chiK k W)
    · filter_upwards [eventually_gt_atTop 0] with n hn k using norm_weight_term_le g k hn W
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using (hasSum_smoothed g hn W).tsum_eq

theorem density_nonneg {g : ℕ} (hg : 2 ≤ g) (W : SUN 2) : 0 ≤ density g W := by
  refine ge_of_tendsto (tendsto_smoothed hg W) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [smoothed_eq g hn]
  exact div_nonneg (integral_nonneg fun x => (plaqWeight_pos _ _).le) (Zβ_pos _).le

theorem continuous_smoothed (g : ℕ) {n : ℕ} (hn : 0 < n) : Continuous (smoothed g n) :=
  ((surface_series (by exact_mod_cast hn) 0 g).continuous).div_const _

/-- The test function at the inverse curvature, against the density. -/
theorem integral_inv_hol {g : ℕ} (hg : 2 ≤ g) {f : SUN 2 → ℝ} (hf : Continuous f) :
    ∫ x, f (hol g x)⁻¹ ∂connHaar g = ∫ W, f W * density g W ∂sunHaar 2 := by
  obtain ⟨M, hM⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  have hM' : ∀ W, ‖f W‖ ≤ M := fun W => hM _ ⟨W, Set.mem_univ _, rfl⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 1)
  -- the smoothed curvature against `f` tends to the density against `f`
  have hA : Tendsto (fun n : ℕ => ∫ W, f W * smoothed g n W ∂sunHaar 2) atTop (𝓝 (∫ W, f W * density g W ∂sunHaar 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * ∑' k : ℕ, ((k : ℝ) + 1) ^ (2 - 2 * (g : ℤ))) ?_ ?_
      (integrable_const _) (ae_of_all _ fun W => (tendsto_smoothed hg W).const_mul (f W))
    · filter_upwards [eventually_gt_atTop 0] with n hn using (hf.mul (continuous_smoothed g hn)).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop 0] with n hn
      refine ae_of_all _ fun W => ?_
      rw [norm_mul]
      exact mul_le_mul (hM' W) (norm_smoothed_le hg hn W) (norm_nonneg _) hM0
  -- it is an integral over the connections of an average of `f` near the inverse curvature
  have hB : ∀ n : ℕ, 0 < n → ∫ W, f W * smoothed g n W ∂sunHaar 2 =
      ∫ x, (∫ V, f ((hol g x)⁻¹ * V) * plaqWeight n V ∂sunHaar 2) / Zβ n ∂connHaar g := by
    intro n hn
    have hc : Continuous fun q : SUN 2 × Conn g => f q.1 * plaqWeight n (hol g q.2 * q.1) :=
      (hf.comp continuous_fst).mul ((continuous_plaqWeight _).comp (((continuous_hol g).comp continuous_snd).mul continuous_fst))
    simp only [smoothed_eq g hn, mul_div_assoc', ← integral_const_mul]
    rw [integral_div, integral_div, integral_integral_swap (integrable_of_continuous_of_compact _ hc)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have h := integral_mul_left_eq_self (μ := sunHaar 2) (fun V => f ((hol g x)⁻¹ * V) * plaqWeight n V) (hol g x)
    simp only [inv_mul_cancel_left] at h
    exact h
  have hC : Tendsto (fun n : ℕ => ∫ x, (∫ V, f ((hol g x)⁻¹ * V) * plaqWeight n V ∂sunHaar 2) / Zβ n ∂connHaar g) atTop
      (𝓝 (∫ x, f (hol g x)⁻¹ ∂connHaar g)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · have hc : Continuous fun q : Conn g × SUN 2 => f ((hol g q.1)⁻¹ * q.2) * plaqWeight n q.2 :=
        (hf.comp ((((continuous_hol g).comp continuous_fst).inv).mul continuous_snd)).mul
          ((continuous_plaqWeight _).comp continuous_snd)
      exact ((integrable_of_continuous_of_compact ((connHaar g).prod (sunHaar 2)) hc).integral_prod_left.div_const _).aestronglyMeasurable
    · refine ae_of_all _ fun x => ?_
      rw [norm_div, Real.norm_eq_abs (Zβ n), abs_of_pos (Zβ_pos _), div_le_iff₀ (Zβ_pos _)]
      have hi : Integrable (fun V => M * plaqWeight n V) (sunHaar 2) := (integrable_sunHaar (continuous_plaqWeight _)).const_mul M
      refine (norm_integral_le_of_norm_le hi (ae_of_all _ fun V => ?_)).trans_eq (integral_const_mul _ _)
      rw [norm_mul, Real.norm_eq_abs (plaqWeight _ _), abs_of_pos (plaqWeight_pos _ _)]
      exact mul_le_mul_of_nonneg_right (hM' _) (plaqWeight_pos _ _).le
    · refine ae_of_all _ fun x => ?_
      have h := tendsto_peak (F := fun V => f ((hol g x)⁻¹ * V)) (hf.comp (continuous_const.mul continuous_id))
      simpa using h
  refine tendsto_nhds_unique hC (hA.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn using hB n hn

/-- **Integrals of the curvature against its density.** -/
theorem integral_hol {g : ℕ} (hg : 2 ≤ g) {f : SUN 2 → ℝ} (hf : Continuous f) :
    ∫ x, f (hol g x) ∂connHaar g = ∫ W, f W * density g W ∂sunHaar 2 := by
  have h := integral_inv_hol hg (hf.comp continuous_inv)
  simp only [Function.comp, inv_inv] at h
  rw [h, ← integral_inv_eq_self (fun W => f W * density g W) (sunHaar 2)]
  simp only [density_inv]

/-- **The law of the curvature** under Haar measure is `density g` times Haar measure. -/
theorem map_hol {g : ℕ} (hg : 2 ≤ g) :
    Measure.map (hol g) (connHaar g) = (sunHaar 2).withDensity fun W => ENNReal.ofReal (density g W) := by
  have hint : Integrable (density g) (sunHaar 2) := integrable_sunHaar (continuous_density hg)
  have : IsFiniteMeasure ((sunHaar 2).withDensity fun W => ENNReal.ofReal (density g W)) :=
    isFiniteMeasure_withDensity_ofReal hint.2
  have : IsProbabilityMeasure (Measure.map (hol g) (connHaar g)) :=
    Measure.isProbabilityMeasure_map (continuous_hol g).aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => ?_
  rw [integral_map (continuous_hol g).aemeasurable f.continuous.aestronglyMeasurable, integral_hol hg f.continuous,
    integral_withDensity_eq_integral_toReal_smul (continuous_density hg).measurable.ennreal_ofReal
      (ae_of_all _ fun W => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun W => ?_)
  simp only [ENNReal.toReal_ofReal (density_nonneg hg W), smul_eq_mul]
  ring

/-- The volume of the connections with curvature in `s`. -/
theorem volume_preimage {g : ℕ} (hg : 2 ≤ g) {s : Set (SUN 2)} (hs : MeasurableSet s) :
    (connHaar g).real (hol g ⁻¹' s) = ∫ W in s, density g W ∂sunHaar 2 := by
  rw [measureReal_def, ← Measure.map_apply (continuous_hol g).measurable hs, map_hol hg, withDensity_apply _ hs,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun W => density_nonneg hg W)
      (continuous_density hg).aestronglyMeasurable]

/-! ## 5. The density at a point is a ratio of volumes -/

/-- The group elements within `ε` of `W₀` in the Wilson action. -/
def tube (W₀ : SUN 2) (ε : ℝ) : Set (SUN 2) := {U | 1 - ε < halfReTr (U * W₀⁻¹)}

theorem isOpen_tube (W₀ : SUN 2) (ε : ℝ) : IsOpen (tube W₀ ε) :=
  isOpen_lt continuous_const (continuous_halfReTr.comp (continuous_id.mul continuous_const))

/-- On a compact space, the points where `½ Re tr φ` is within `ε` of `1` shrink to the set `φ = 1`. -/
theorem eventually_subset {X : Type*} [TopologicalSpace X] [CompactSpace X] {φ : X → SUN 2} (hφ : Continuous φ) {O : Set X}
    (hO : IsOpen O) (h : ∀ x, φ x = 1 → x ∈ O) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), {x | 1 - ε < halfReTr (φ x)} ⊆ O := by
  rcases (Oᶜ).eq_empty_or_nonempty with he | hne
  · exact Eventually.of_forall fun ε x _ => by
      by_contra hx
      exact (he ▸ hx : x ∈ (∅ : Set X))
  · obtain ⟨x₁, hx₁, hmax⟩ := hO.isClosed_compl.isCompact.exists_isMaxOn hne (continuous_halfReTr.comp hφ).continuousOn
    have hlt : halfReTr (φ x₁) < 1 := halfReTr_lt_one fun h1 => hx₁ (h x₁ h1)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 - halfReTr (φ x₁) by linarith)] with ε hε x hx
    by_contra hxO
    have h1 : halfReTr (φ x) ≤ halfReTr (φ x₁) := hmax hxO
    have h2 : 1 - ε < halfReTr (φ x) := hx
    linarith [hε.2]

/-- Every tube has the volume of the tube at the identity. -/
theorem volume_tube (W₀ : SUN 2) (ε : ℝ) : (sunHaar 2).real (tube W₀ ε) = (sunHaar 2).real (tube 1 ε) := by
  have h : tube W₀ ε = (fun U => U * W₀⁻¹) ⁻¹' tube 1 ε := by
    ext U; simp [tube]
  rw [measureReal_def, measureReal_def, h, measure_preimage_mul_right]

theorem volume_tube_pos (W₀ : SUN 2) {ε : ℝ} (hε : 0 < ε) : 0 < (sunHaar 2).real (tube W₀ ε) :=
  ENNReal.toReal_pos ((isOpen_tube W₀ ε).measure_pos _ ⟨W₀, by simp [tube, halfReTr_one, hε]⟩).ne' (measure_ne_top _ _)

/-- **The density is a ratio of volumes**: the connections with curvature within `ε` of `W₀`, over the group elements within `ε` of
`W₀`, as `ε → 0`. -/
theorem tendsto_ratio {g : ℕ} (hg : 2 ≤ g) (W₀ : SUN 2) :
    Tendsto (fun ε => (connHaar g).real {x | 1 - ε < halfReTr (hol g x * W₀⁻¹)} / (sunHaar 2).real (tube W₀ ε)) (𝓝[>] 0)
      (𝓝 (density g W₀)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hO : IsOpen {U | |density g U - density g W₀| < δ / 2} :=
    isOpen_lt ((continuous_density hg).sub continuous_const).abs continuous_const
  have hsub := eventually_subset (φ := fun U : SUN 2 => U * W₀⁻¹) (continuous_id.mul continuous_const) hO fun U hU => by
    rw [mul_inv_eq_one.1 hU]; simpa using half_pos hδ
  filter_upwards [hsub, self_mem_nhdsWithin] with ε hε hpos
  have hv := volume_tube_pos W₀ (Set.mem_Ioi.1 hpos)
  have hm := (isOpen_tube W₀ ε).measurableSet
  have e1 : (connHaar g).real {x | 1 - ε < halfReTr (hol g x * W₀⁻¹)} = ∫ W in tube W₀ ε, density g W ∂sunHaar 2 :=
    volume_preimage hg hm
  have hint : IntegrableOn (density g) (tube W₀ ε) (sunHaar 2) := (integrable_sunHaar (continuous_density hg)).integrableOn
  have e2 : ∫ W in tube W₀ ε, (density g W - density g W₀) ∂sunHaar 2 =
      (∫ W in tube W₀ ε, density g W ∂sunHaar 2) - (sunHaar 2).real (tube W₀ ε) * density g W₀ := by
    rw [integral_sub hint (integrable_const _), setIntegral_const, smul_eq_mul]
  have hb : ‖∫ W in tube W₀ ε, (density g W - density g W₀) ∂sunHaar 2‖ ≤ δ / 2 * (sunHaar 2).real (tube W₀ ε) :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun W hW => (hε hW).le
  rw [e2, Real.norm_eq_abs] at hb
  rw [Real.dist_eq, e1, div_sub' hv.ne', abs_div, abs_of_pos hv, div_lt_iff₀ hv]
  nlinarith

/-- **Only the flat connections count**: every open set that contains them contains, for small `ε`, every connection whose curvature is
within `ε` of `1`. -/
theorem near_flat (g : ℕ) {O : Set (Conn g)} (hO : IsOpen O) (h : flat g ⊆ O) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), {x | 1 - ε < halfReTr (hol g x)} ⊆ O :=
  eventually_subset (continuous_hol g) hO fun _ hx => h hx

/-! ## 6. The values at the flat connections -/

theorem density_one {g : ℕ} (hg : 2 ≤ g) : ((density g 1 : ℝ) : ℂ) = riemannZeta (2 * g - 2) := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hz : 1 < (2 * (g : ℂ) - 2).re := by simp; linarith
  refine (Complex.hasSum_ofReal.2 (hasSum_density hg 1)).unique ((hasSum_zeta hz).congr_fun fun k => ?_)
  have h := genus_term g k 0
  simp only [Complex.cpow_zero, div_one, mul_zero, zero_add] at h
  rw [← h, chiK_one, coeff_mul_dim]; push_cast; rfl

theorem density_negOne {g : ℕ} (hg : 2 ≤ g) :
    ((density g negOne : ℝ) : ℂ) = (1 - 2 ^ (3 - 2 * (g : ℂ))) * riemannZeta (2 * g - 2) := by
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hz : 1 < (2 * (g : ℂ) - 2).re := by simp; linarith
  have he := hasSum_eta hz
  rw [show (1 : ℂ) - (2 * (g : ℂ) - 2) = 3 - 2 * g by ring] at he
  refine (Complex.hasSum_ofReal.2 (hasSum_density hg negOne)).unique (he.congr_fun fun k => ?_)
  have h := genus_term g k 0
  simp only [Complex.cpow_zero, div_one, mul_zero, zero_add] at h
  have h1 := chiK_negOne_mul k 1
  rw [mul_one, chiK_one] at h1
  rw [h1, show coeff g k * ((-1) ^ k * ((k : ℝ) + 1)) = (-1) ^ k * (coeff g k * ((k : ℝ) + 1)) by ring, coeff_mul_dim, div_eq_mul_one_div,
    ← h]
  push_cast; rfl

/-- **The density of the flat connections is `ζ(2g − 2)`**: the volume of the connections of action below `ε` over the volume of the
group elements of action below `ε`, as `ε → 0`. -/
theorem flat_density {g : ℕ} (hg : 2 ≤ g) :
    Tendsto (fun ε => (((connHaar g).real {x | 1 - ε < halfReTr (hol g x)} / (sunHaar 2).real {U | 1 - ε < halfReTr U} : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (riemannZeta (2 * g - 2))) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_ratio hg 1)
  rw [density_one hg] at h
  simpa only [Function.comp_def, tube, inv_one, mul_one] using h

/-- **In genus two** the density of the flat connections is `π²/6`. -/
theorem flat_density_two :
    Tendsto (fun ε => (connHaar 2).real {x | 1 - ε < halfReTr (hol 2 x)} / (sunHaar 2).real {U | 1 - ε < halfReTr U})
      (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 6)) := by
  have h := tendsto_ratio (g := 2) le_rfl 1
  have e : density 2 1 = Real.pi ^ 2 / 6 := by
    have h1 := density_one (g := 2) le_rfl
    rw [show (2 * ((2 : ℕ) : ℂ) - 2) = 2 by norm_num, riemannZeta_two] at h1
    exact_mod_cast h1
  rw [e] at h
  simpa only [tube, inv_one, mul_one] using h

/-- **With one unit of 't Hooft flux** the density is `(1 − 2^(3 − 2g)) ζ(2g − 2)`. -/
theorem twisted_density {g : ℕ} (hg : 2 ≤ g) :
    Tendsto (fun ε => (((connHaar g).real {x | 1 - ε < halfReTr (hol g x * negOne⁻¹)} / (sunHaar 2).real (tube negOne ε) : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 ((1 - 2 ^ (3 - 2 * (g : ℂ))) * riemannZeta (2 * g - 2))) := by
  have h := (Complex.continuous_ofReal.tendsto _).comp (tendsto_ratio hg negOne)
  rw [density_negOne hg] at h
  exact h

/-- **`ζ(2g − 2)` comes from the flat connections**, for `g ≥ 2`: it is the zero-area limit of continuum `SU(2)` Yang–Mills in genus `g`,
and it is the density of the flat connections, read on the connections of action below `ε` as `ε → 0`, which lie in any given open set
around the flat ones. The flat ones are the representations of the surface group. -/
theorem zeta_from_flat_connections {g : ℕ} (hg : 2 ≤ g) :
    Tendsto (fun t => ((ymGenus g t : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (riemannZeta (2 * g - 2))) ∧
      Tendsto (fun ε => (((connHaar g).real {x | 1 - ε < halfReTr (hol g x)} / (sunHaar 2).real {U | 1 - ε < halfReTr U} : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (riemannZeta (2 * g - 2))) ∧
      (∀ O : Set (Conn g), IsOpen O → flat g ⊆ O → ∀ᶠ ε in 𝓝[>] (0 : ℝ), {x | 1 - ε < halfReTr (hol g x)} ⊆ O) ∧
      Nonempty (flat g ≃ (SurfaceGroup g →* SUN 2)) :=
  ⟨tendsto_zero_area hg, flat_density hg, fun _ hO h => near_flat g hO h, ⟨flatEquivHom g⟩⟩

end RH.FlatConnections
