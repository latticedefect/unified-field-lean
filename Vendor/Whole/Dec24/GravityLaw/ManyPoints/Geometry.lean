import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Slices
import Vendor.Whole.Dec24.GravityLaw.ManyPoints.Perturbation

/-!
# The energy form of `N` points of space

* `Core N`: the `C²` functions of `N` points of the upper half plane that vanish when one point is on a wall of the table
  and the others are in the table, square-integrable with their gradient and their Laplacians.
* `lapAt i F`: the hyperbolic Laplacian `−y²Δ` of the tree in the variable `z_i`; `Dx i F`, `Dy i F`: the components
  `y_i ∂_{x_i} F`, `y_i ∂_{y_i} F` of the hyperbolic gradient.
* `green_core`: `⟪F, lapAt i K⟫ = ⟪Dx i F, Dx i K⟫ + ⟪Dy i F, Dy i K⟫` in `HN N`.
* `QN N`: the closure of the core for the norm `‖F‖² + ∑_i (‖Dx i F‖² + ‖Dy i F‖²)`, and `embN N : QN N → HN N`.
  `embN_injective`: the energy form is closable, so `QN N` is a space of functions and the form on it is closed.
* `mass_core`: `4π² ∫ (y_i |F|)² ≤ ‖Dx i F‖²`.

On the proof path: the sum of the hyperbolic Laplacians of the `N` points with the Dirichlet condition on the walls is the
self-adjoint operator of this form.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.ManyPoints

open MeasureTheory Set UpperHalfPlane Filter RH.BilliardBound

open scoped Topology ENNReal ComplexConjugate Real InnerProductSpace

variable {N : ℕ}

/-! ## 1. Functions of `N` points and their derivatives -/

/-- The complex coordinates of `N` points of `ℍ`. -/
def cz (z : Fin N → ℍ) : Fin N → ℂ := fun i => z i

/-- `N` points of the upper half plane, in complex coordinates. -/
def upN (N : ℕ) : Set (Fin N → ℂ) := {z | ∀ i, 0 < (z i).im}

theorem isOpen_upN : IsOpen (upN N) := by
  have : upN N = ⋂ i, (fun z : Fin N → ℂ => (z i).im) ⁻¹' Ioi 0 := by ext z; simp [upN]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (by fun_prop)

theorem cz_mem (z : Fin N → ℍ) : cz z ∈ upN N := fun i => (z i).im_pos

theorem continuous_cz : Continuous (cz : (Fin N → ℍ) → Fin N → ℂ) :=
  continuous_pi fun i => continuous_coe.comp (continuous_apply i)

/-- `F` as a function of the point `i`, the others at `z`. -/
def sl (F : (Fin N → ℂ) → ℂ) (z : Fin N → ℂ) (i : Fin N) : ℂ → ℂ := fun w => F (Function.update z i w)

theorem cz_update (z : Fin N → ℍ) (i : Fin N) (w : ℍ) : cz (Function.update z i w) = Function.update (cz z) i w := by
  funext k
  by_cases h : k = i
  · subst h; simp [cz]
  · simp [cz, Function.update_of_ne h]

theorem sl_update (F : (Fin N → ℂ) → ℂ) (z : Fin N → ℍ) (i : Fin N) (w : ℍ) :
    sl F (cz (Function.update z i w)) i = sl F (cz z) i := by
  funext v; rw [sl, sl, cz_update, Function.update_idem]

theorem sl_self (F : (Fin N → ℂ) → ℂ) (z : Fin N → ℍ) (i : Fin N) : sl F (cz z) i (z i) = F (cz z) := by
  rw [sl, show ((z i : ℍ) : ℂ) = cz z i from rfl, Function.update_eq_self]

theorem F_update (F : (Fin N → ℂ) → ℂ) (z : Fin N → ℍ) (i : Fin N) (w : ℍ) :
    F (cz (Function.update z i w)) = sl F (cz z) i w := by rw [cz_update]; rfl

theorem update_mem_upN {z : Fin N → ℂ} (hz : z ∈ upN N) (i : Fin N) {w : ℂ} (hw : w ∈ upper) :
    Function.update z i w ∈ upN N := fun k => by
  by_cases h : k = i
  · subst h; rw [Function.update_self]; exact hw
  · rw [Function.update_of_ne h]; exact hz k

theorem sl_contDiffOn {n : WithTop ℕ∞} {F : (Fin N → ℂ) → ℂ} (h : ContDiffOn ℝ n F (upN N)) {z : Fin N → ℂ}
    (hz : z ∈ upN N) (i : Fin N) : ContDiffOn ℝ n (sl F z i) upper :=
  h.comp (contDiff_update n z i).contDiffOn fun _ hw => update_mem_upN hz i hw

/-- The component `y_i ∂F/∂x_i` of the hyperbolic gradient. -/
def Dx (i : Fin N) (F : (Fin N → ℂ) → ℂ) (z : Fin N → ℍ) : ℂ :=
  ((z i).im : ℂ) * px (sl F (cz z) i) ((z i).re, (z i).im)

/-- The component `y_i ∂F/∂y_i` of the hyperbolic gradient. -/
def Dy (i : Fin N) (F : (Fin N → ℂ) → ℂ) (z : Fin N → ℍ) : ℂ :=
  ((z i).im : ℂ) * py (sl F (cz z) i) ((z i).re, (z i).im)

/-- **The hyperbolic Laplacian `−y²Δ` in the variable `z_i`.** -/
def lapAt (i : Fin N) (F : (Fin N → ℂ) → ℂ) (z : Fin N → ℍ) : ℂ :=
  RH.Paths.Scattering.hypLap (sl F (cz z) i) (z i)

theorem fderiv_sl {F : (Fin N → ℂ) → ℂ} (h : ContDiffOn ℝ 1 F (upN N)) (z : Fin N → ℍ) (i : Fin N) (v : ℂ) :
    fderiv ℝ (sl F (cz z) i) (z i) v = fderiv ℝ F (cz z) (Pi.single i v) := by
  have h1 : HasFDerivAt F (fderiv ℝ F (cz z)) (cz z) :=
    ((h.differentiableOn one_ne_zero).differentiableAt (isOpen_upN.mem_nhds (cz_mem z))).hasFDerivAt
  have h2 := hasFDerivAt_update (𝕜 := ℝ) (cz z) (i := i) (z i : ℂ)
  have e : Function.update (cz z) i (z i : ℂ) = cz z := Function.update_eq_self i (cz z)
  rw [← e] at h1
  have h3 := (h1.comp (z i : ℂ) h2).fderiv
  rw [show sl F (cz z) i = F ∘ Function.update (cz z) i from rfl, h3, e, ContinuousLinearMap.comp_apply]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

theorem Dx_eq {F : (Fin N → ℂ) → ℂ} (h : ContDiffOn ℝ 1 F (upN N)) (i : Fin N) (z : Fin N → ℍ) :
    Dx i F z = ((z i).im : ℂ) * fderiv ℝ F (cz z) (Pi.single i 1) := by
  rw [Dx, px_eq (sl_contDiffOn h (cz_mem z) i) (z i).im_pos]
  simp only [coe_xy]
  rw [fderiv_sl h]

theorem Dy_eq {F : (Fin N → ℂ) → ℂ} (h : ContDiffOn ℝ 1 F (upN N)) (i : Fin N) (z : Fin N → ℍ) :
    Dy i F z = ((z i).im : ℂ) * fderiv ℝ F (cz z) (Pi.single i Complex.I) := by
  rw [Dy, py_eq (sl_contDiffOn h (cz_mem z) i) (z i).im_pos]
  simp only [coe_xy]
  rw [fderiv_sl h]

theorem continuous_F {F : (Fin N → ℂ) → ℂ} (h : ContDiffOn ℝ 1 F (upN N)) : Continuous fun z : Fin N → ℍ => F (cz z) :=
  h.continuousOn.comp_continuous continuous_cz cz_mem

theorem continuous_fderiv {F : (Fin N → ℂ) → ℂ} (h : ContDiffOn ℝ 1 F (upN N)) (i : Fin N) (v : ℂ) :
    Continuous fun z : Fin N → ℍ => ((z i).im : ℂ) * fderiv ℝ F (cz z) (Pi.single i v) := by
  have h1 : Continuous fun z : Fin N → ℍ => fderiv ℝ F (cz z) :=
    (h.continuousOn_fderiv_of_isOpen isOpen_upN le_rfl).comp_continuous continuous_cz cz_mem
  exact (Complex.continuous_ofReal.comp (continuous_im.comp (continuous_apply i))).mul (h1.clm_apply continuous_const)

theorem continuous_Dx {F : (Fin N → ℂ) → ℂ} (h : ContDiffOn ℝ 1 F (upN N)) (i : Fin N) : Continuous (Dx i F) := by
  rw [funext (Dx_eq h i)]; exact continuous_fderiv h i 1

theorem continuous_Dy {F : (Fin N → ℂ) → ℂ} (h : ContDiffOn ℝ 1 F (upN N)) (i : Fin N) : Continuous (Dy i F) := by
  rw [funext (Dy_eq h i)]; exact continuous_fderiv h i Complex.I

/-! ## 2. The core -/

/-- The functions on which the Laplacians act: `C²`, zero on the walls, square-integrable with their gradient and their
Laplacians. -/
structure IsCore (F : (Fin N → ℂ) → ℂ) : Prop where
  smooth : ContDiffOn ℝ 2 F (upN N)
  walls : ∀ (i : Fin N) (z : Fin N → ℍ), (∀ k, k ≠ i → z k ∈ tile) → Walls (sl F (cz z) i)
  mem : MemLp (fun z => F (cz z)) 2 (muN N)
  memx : ∀ i, MemLp (Dx i F) 2 (muN N)
  memy : ∀ i, MemLp (Dy i F) 2 (muN N)
  meml : ∀ i, MemLp (lapAt i F) 2 (muN N)

theorem IsCore.c1 {F : (Fin N → ℂ) → ℂ} (h : IsCore F) : ContDiffOn ℝ 1 F (upN N) := h.smooth.of_le (by norm_num)

/-- `c F + G`. -/
def combN (c : ℂ) (F G : (Fin N → ℂ) → ℂ) (z : Fin N → ℂ) : ℂ := c * F z + G z

section comb

variable {F G : (Fin N → ℂ) → ℂ} (hF : ContDiffOn ℝ 2 F (upN N)) (hG : ContDiffOn ℝ 2 G (upN N)) (c : ℂ)
include hF hG

theorem Dx_comb (i : Fin N) (z : Fin N → ℍ) : Dx i (combN c F G) z = c * Dx i F z + Dx i G z := by
  have h := WeylLaw.px_comb (c := c) (sl_contDiffOn (hF.of_le (by norm_num)) (cz_mem z) i)
    (sl_contDiffOn (hG.of_le (by norm_num)) (cz_mem z) i) (p := ((z i).re, (z i).im)) (z i).im_pos
  rw [Dx, show sl (combN c F G) (cz z) i = WeylLaw.comb c (sl F (cz z) i) (sl G (cz z) i) from rfl, h, Dx, Dx]
  ring

theorem Dy_comb (i : Fin N) (z : Fin N → ℍ) : Dy i (combN c F G) z = c * Dy i F z + Dy i G z := by
  have h := WeylLaw.py_comb (c := c) (sl_contDiffOn (hF.of_le (by norm_num)) (cz_mem z) i)
    (sl_contDiffOn (hG.of_le (by norm_num)) (cz_mem z) i) (p := ((z i).re, (z i).im)) (z i).im_pos
  rw [Dy, show sl (combN c F G) (cz z) i = WeylLaw.comb c (sl F (cz z) i) (sl G (cz z) i) from rfl, h, Dy, Dy]
  ring

theorem hypLap_at (ψ : ℂ → ℂ) (z : ℍ) :
    RH.Paths.Scattering.hypLap ψ z = -((z.im : ℂ) ^ 2) * (pxx ψ (z.re, z.im) + pyy ψ (z.re, z.im)) := by
  have := hypLap_eq ψ (z.re, z.im)
  simpa only [coe_xy] using this

theorem lapAt_comb (i : Fin N) (z : Fin N → ℍ) : lapAt i (combN c F G) z = c * lapAt i F z + lapAt i G z := by
  have h1 := WeylLaw.pxx_comb (c := c) (sl_contDiffOn hF (cz_mem z) i) (sl_contDiffOn hG (cz_mem z) i)
    (p := ((z i).re, (z i).im)) (z i).im_pos
  have h2 := WeylLaw.pyy_comb (c := c) (sl_contDiffOn hF (cz_mem z) i) (sl_contDiffOn hG (cz_mem z) i)
    (p := ((z i).re, (z i).im)) (z i).im_pos
  rw [lapAt, lapAt, lapAt, hypLap_at hF hG, hypLap_at hF hG, hypLap_at hF hG,
    show sl (combN c F G) (cz z) i = WeylLaw.comb c (sl F (cz z) i) (sl G (cz z) i) from rfl, h1, h2]
  ring

end comb

theorem IsCore.comb {F G : (Fin N → ℂ) → ℂ} (hF : IsCore F) (hG : IsCore G) (c : ℂ) : IsCore (combN c F G) where
  smooth := (contDiffOn_const.mul hF.smooth).add hG.smooth
  walls i z hz := fun x y h1 h2 h3 h4 h5 => by
    show c * sl F (cz z) i _ + sl G (cz z) i _ = 0
    rw [hF.walls i z hz x y h1 h2 h3 h4 h5, hG.walls i z hz x y h1 h2 h3 h4 h5]
    ring
  mem := (hF.mem.const_mul c).add hG.mem
  memx i := ((hF.memx i).const_mul c).add (hG.memx i) |>.congr_norm
    (continuous_Dx ((contDiffOn_const.mul hF.c1).add hG.c1) i).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Dx_comb hF.smooth hG.smooth]; rfl)
  memy i := ((hF.memy i).const_mul c).add (hG.memy i) |>.congr_norm
    (continuous_Dy ((contDiffOn_const.mul hF.c1).add hG.c1) i).aestronglyMeasurable
    (ae_of_all _ fun z => by rw [Dy_comb hF.smooth hG.smooth]; rfl)
  meml i := by
    have h := ((hF.meml i).const_mul c).add (hG.meml i)
    refine (memLp_congr_ae (ae_of_all _ fun z => ?_)).1 h
    rw [lapAt_comb hF.smooth hG.smooth]; rfl

theorem isCore_zero : IsCore (fun _ : Fin N → ℂ => (0 : ℂ)) := by
  have hs : ∀ (z : Fin N → ℂ) i, sl (fun _ : Fin N → ℂ => (0 : ℂ)) z i = fun _ => 0 := fun _ _ => rfl
  have h1 : ∀ i, Dx i (fun _ : Fin N → ℂ => (0 : ℂ)) = fun _ => 0 := fun i => by
    funext z; rw [Dx, hs]; simp [px]
  have h2 : ∀ i, Dy i (fun _ : Fin N → ℂ => (0 : ℂ)) = fun _ => 0 := fun i => by
    funext z; rw [Dy, hs]; simp [py]
  have h3 : ∀ i, lapAt i (fun _ : Fin N → ℂ => (0 : ℂ)) = fun _ => 0 := fun i => by
    funext z; rw [lapAt, hs]; simp [RH.Paths.Scattering.hypLap]
  exact ⟨contDiffOn_const, fun _ _ _ _ _ _ _ _ _ _ => rfl, MemLp.zero', fun i => by rw [h1]; exact MemLp.zero',
    fun i => by rw [h2]; exact MemLp.zero', fun i => by rw [h3]; exact MemLp.zero'⟩

/-- **The core of the energy form of `N` points.** -/
def Core (N : ℕ) : Submodule ℂ ((Fin N → ℂ) → ℂ) where
  carrier := {F | IsCore F}
  zero_mem' := isCore_zero
  add_mem' := fun {F G} hF hG => by
    have h := hF.comb hG 1
    rwa [show combN 1 F G = F + G from funext fun z => by simp [combN]] at h
  smul_mem' := fun c F hF => by
    have h := hF.comb isCore_zero c
    rwa [show combN c F (fun _ => 0) = c • F from funext fun z => by simp [combN]] at h

theorem add_eq_comb (F G : (Fin N → ℂ) → ℂ) : F + G = combN 1 F G := funext fun z => by simp [combN]

theorem smul_eq_comb (c : ℂ) (F : (Fin N → ℂ) → ℂ) : c • F = combN c F (fun _ => 0) := funext fun z => by simp [combN]

/-! ## 3. The gradient as a vector -/

/-- The components of a function and its gradient: `none` is the function, `(i, true)` is `Dx i`, `(i, false)` is `Dy i`. -/
abbrev Comp (N : ℕ) := Option (Fin N × Bool)

/-- The component `c` of `(F, ∇F)`. -/
def comp (F : (Fin N → ℂ) → ℂ) : Comp N → (Fin N → ℍ) → ℂ
  | none => fun z => F (cz z)
  | some (i, true) => Dx i F
  | some (i, false) => Dy i F

theorem IsCore.memc {F : (Fin N → ℂ) → ℂ} (h : IsCore F) (c : Comp N) : MemLp (comp F c) 2 (muN N) := by
  rcases c with _ | ⟨i, _ | _⟩
  · exact h.mem
  · exact h.memy i
  · exact h.memx i

theorem comp_comb {F G : (Fin N → ℂ) → ℂ} (hF : IsCore F) (hG : IsCore G) (c : ℂ) (k : Comp N) (z : Fin N → ℍ) :
    comp (combN c F G) k z = c * comp F k z + comp G k z := by
  rcases k with _ | ⟨i, _ | _⟩
  · rfl
  · exact Dy_comb hF.smooth hG.smooth c i z
  · exact Dx_comb hF.smooth hG.smooth c i z

theorem comp_zero (k : Comp N) (z : Fin N → ℍ) : comp (fun _ : Fin N → ℂ => (0 : ℂ)) k z = 0 := by
  have h := comp_comb (N := N) isCore_zero isCore_zero 1 k z
  rw [show combN 1 (fun _ : Fin N → ℂ => (0 : ℂ)) (fun _ => 0) = fun _ => 0 from funext fun z => by simp [combN]] at h
  linear_combination -h

/-- The component `c` of `(F, ∇F)` as a vector of the state space. -/
def cv (c : Comp N) : Core N →ₗ[ℂ] HN N where
  toFun F := (IsCore.memc F.2 c).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    show comp ((F : (Fin N → ℂ) → ℂ) + (G : (Fin N → ℂ) → ℂ)) c z = comp F.1 c z + comp G.1 c z
    rw [add_eq_comb, comp_comb F.2 G.2, one_mul]
  map_smul' a F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    show comp (a • (F : (Fin N → ℂ) → ℂ)) c z = a * comp F.1 c z
    rw [smul_eq_comb, comp_comb F.2 isCore_zero, comp_zero, add_zero]

/-- The Laplacian in `z_i` of a function of the core, as a vector of the state space. -/
def lv (i : Fin N) : Core N →ₗ[ℂ] HN N where
  toFun F := (IsCore.meml F.2 i).toLp _
  map_add' F G := by
    rw [← MemLp.toLp_add]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    show lapAt i ((F : (Fin N → ℂ) → ℂ) + (G : (Fin N → ℂ) → ℂ)) z = lapAt i F.1 z + lapAt i G.1 z
    rw [add_eq_comb, lapAt_comb (IsCore.smooth F.2) (IsCore.smooth G.2), one_mul]
  map_smul' a F := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (ae_of_all _ fun z => ?_)
    show lapAt i (a • (F : (Fin N → ℂ) → ℂ)) z = a * lapAt i F.1 z
    have h0 : lapAt i (fun _ : Fin N → ℂ => (0 : ℂ)) z = 0 := by
      simp [lapAt, sl, RH.Paths.Scattering.hypLap]
    rw [smul_eq_comb, lapAt_comb (IsCore.smooth F.2) isCore_zero.smooth, h0, add_zero]

theorem cv_ae (c : Comp N) (F : Core N) : (cv c F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] comp F.1 c :=
  (IsCore.memc F.2 c).coeFn_toLp

theorem lv_ae (i : Fin N) (F : Core N) : (lv i F : (Fin N → ℍ) → ℂ) =ᵐ[muN N] lapAt i F.1 :=
  (IsCore.meml F.2 i).coeFn_toLp

/-! ## 4. Green's identity for `N` points -/

/-- Two sesquilinear expressions with the same diagonal are equal. -/
theorem polarize {V E : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B C D : V →ₗ[ℂ] E) (h : ∀ x, ⟪A x, B x⟫_ℂ = ⟪C x, C x⟫_ℂ + ⟪D x, D x⟫_ℂ) (x y : V) :
    ⟪A x, B y⟫_ℂ = ⟪C x, C y⟫_ℂ + ⟪D x, D y⟫_ℂ := by
  have h0 := h x
  have h1 := h y
  have h2 := h (x + y)
  have h3 := h (x + Complex.I • y)
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_I] at h2 h3
  have h4 : (2 : ℂ) * ⟪A x, B y⟫_ℂ = 2 * (⟪C x, C y⟫_ℂ + ⟪D x, D y⟫_ℂ) := by
    linear_combination h2 - Complex.I * h3 + (Complex.I - 1) * h0 + (Complex.I ^ 2 * (-Complex.I) - 1) * h1 +
      (⟪A x, B y⟫_ℂ - ⟪C x, C y⟫_ℂ - ⟪D x, D y⟫_ℂ) * (Complex.I_sq) -
      (⟪A y, B x⟫_ℂ - ⟪C y, C x⟫_ℂ - ⟪D y, D x⟫_ℂ) * (Complex.I_sq)
  exact mul_left_cancel₀ two_ne_zero h4

theorem green_diag (i : Fin N) (F : Core N) : ⟪cv none F, lv i F⟫_ℂ =
    ⟪cv (some (i, true)) F, cv (some (i, true)) F⟫_ℂ + ⟪cv (some (i, false)) F, cv (some (i, false)) F⟫_ℂ := by
  have hc : IsCore F.1 := F.2
  -- the energy density in `z_i`
  let e : (Fin N → ℍ) → ℂ := fun z => ((eden (sl F.1 (cz z) i) (z i) : ℝ) : ℂ)
  have he : ∀ z, e z = conj (Dx i F.1 z) * Dx i F.1 z + conj (Dy i F.1 z) * Dy i F.1 z := fun z => by
    rw [Complex.conj_mul', Complex.conj_mul']
    simp only [e, eden, Dx, Dy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (z i).im_pos]
    push_cast
    ring
  have ix : Integrable (fun z => conj (Dx i F.1 z) * Dx i F.1 z) (muN N) :=
    (hc.memx i).star.integrable_mul (hc.memx i)
  have iy : Integrable (fun z => conj (Dy i F.1 z) * Dy i F.1 z) (muN N) :=
    (hc.memy i).star.integrable_mul (hc.memy i)
  have il : Integrable (fun z => conj (F.1 (cz z)) * lapAt i F.1 z) (muN N) := hc.mem.star.integrable_mul (hc.meml i)
  have ie : Integrable e (muN N) := (ix.add iy).congr (ae_of_all _ fun z => (he z).symm)
  have key : ∫ z, conj (F.1 (cz z)) * lapAt i F.1 z ∂muN N = ∫ z, e z ∂muN N := by
    refine integral_slice_eq il ie i fun z hz h1 h2 => ?_
    simp only [F_update, lapAt, sl_update, Function.update_self, e] at h1 h2 ⊢
    exact green_tile (sl_contDiffOn hc.smooth (cz_mem z) i) (hc.walls i z hz) h2 h1
  have hL : ⟪cv none F, lv i F⟫_ℂ = ∫ z, conj (F.1 (cz z)) * lapAt i F.1 z ∂muN N := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [cv_ae none F, lv_ae i F] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, mul_comm]
    rfl
  have hD : ∀ c, ⟪cv c F, cv c F⟫_ℂ = ∫ z, conj (comp F.1 c z) * comp F.1 c z ∂muN N := fun c => by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [cv_ae c F] with z h1
    rw [h1, RCLike.inner_apply, mul_comm]
  rw [hL, key, hD, hD]
  refine Eq.trans ?_ (integral_add ix iy)
  exact integral_congr_ae (ae_of_all _ he)

/-- **Green's identity for `N` points**: `⟪F, −y_i²Δ_i K⟫ = ⟪∇_i F, ∇_i K⟫` on the core. -/
theorem green_core (i : Fin N) (F K : Core N) : ⟪cv none F, lv i K⟫_ℂ =
    ⟪cv (some (i, true)) F, cv (some (i, true)) K⟫_ℂ + ⟪cv (some (i, false)) F, cv (some (i, false)) K⟫_ℂ :=
  polarize (cv none) (lv i) (cv (some (i, true))) (cv (some (i, false))) (green_diag i) F K

/-! ## 5. The form domain -/

/-- The space of vectors `(f, ∇f)`. -/
abbrev GS (N : ℕ) : Type := PiLp 2 fun _ : Comp N => HN N

/-- `F ↦ (F, ∇F)` on the core. -/
def gr : Core N →ₗ[ℂ] GS N where
  toFun F := WithLp.toLp 2 fun c => cv c F
  map_add' F G := by ext1 c; exact map_add (cv c) F G
  map_smul' a F := by ext1 c; exact map_smul (cv c) a F

theorem gr_apply (F : Core N) (c : Comp N) : gr F c = cv c F := rfl

/-- **The form domain of `N` points**: the closure of the core for the norm `‖F‖² + ∑_i ‖∇_i F‖²`. -/
def QN (N : ℕ) : Submodule ℂ (GS N) := (LinearMap.range (gr (N := N))).topologicalClosure

instance : CompleteSpace (QN N) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- A function of the core in the form domain. -/
def toQ : Core N →ₗ[ℂ] QN N := gr.codRestrict (QN N) fun F => Submodule.le_topologicalClosure _ ⟨F, rfl⟩

theorem toQ_apply (F : Core N) (c : Comp N) : (toQ F : GS N) c = cv c F := rfl

/-- A closed condition that holds on the core holds on the form domain. -/
theorem QN_induction {P : GS N → Prop} (hc : IsClosed {u | P u}) (h : ∀ F : Core N, P (gr F)) (u : QN N) : P u := by
  have h1 : (QN N : Set (GS N)) ⊆ {u | P u} := by
    rw [QN, Submodule.topologicalClosure_coe]
    refine closure_minimal ?_ hc
    rintro _ ⟨F, rfl⟩
    exact h F
  exact h1 u.2

/-- The embedding of the form domain in the state space. -/
def embN (N : ℕ) : QN N →L[ℂ] HN N := (PiLp.proj 2 (fun _ : Comp N => HN N) none : GS N →L[ℂ] HN N) ∘L (QN N).subtypeL

theorem embN_apply (u : QN N) : embN N u = (u : GS N) none := rfl

theorem inner_QN (u v : QN N) : ⟪u, v⟫_ℂ = ∑ c, ⟪(u : GS N) c, (v : GS N) c⟫_ℂ := by
  rw [Submodule.coe_inner, PiLp.inner_apply]

theorem norm_QN (u : QN N) : ‖u‖ ^ 2 = ∑ c, ‖(u : GS N) c‖ ^ 2 := by
  rw [Submodule.coe_norm, PiLp.norm_sq_eq_of_L2]

/-- `‖u‖² = ‖u‖²_{L²} + ∑_i (‖y_i ∂_{x_i} u‖² + ‖y_i ∂_{y_i} u‖²)`. -/
theorem norm_QN' (u : QN N) : ‖u‖ ^ 2 = ‖embN N u‖ ^ 2 +
    ∑ i, (‖(u : GS N) (some (i, true))‖ ^ 2 + ‖(u : GS N) (some (i, false))‖ ^ 2) := by
  rw [norm_QN, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rfl

theorem inner_QN' (u v : QN N) : ⟪u, v⟫_ℂ = ⟪embN N u, embN N v⟫_ℂ +
    ∑ i, (⟪(u : GS N) (some (i, true)), (v : GS N) (some (i, true))⟫_ℂ +
      ⟪(u : GS N) (some (i, false)), (v : GS N) (some (i, false))⟫_ℂ) := by
  rw [inner_QN, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rfl

theorem embN_contr (u : QN N) : ‖embN N u‖ ≤ ‖u‖ := by
  have h := norm_QN' u
  have h2 : 0 ≤ ∑ i, (‖(u : GS N) (some (i, true))‖ ^ 2 + ‖(u : GS N) (some (i, false))‖ ^ 2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

/-- Green's identity with a vector of the form domain. -/
theorem green_QN (i : Fin N) (u : QN N) (K : Core N) : ⟪embN N u, lv i K⟫_ℂ =
    ⟪(u : GS N) (some (i, true)), cv (some (i, true)) K⟫_ℂ +
      ⟪(u : GS N) (some (i, false)), cv (some (i, false)) K⟫_ℂ := by
  refine QN_induction (P := fun u : GS N => ⟪u none, lv i K⟫_ℂ =
    ⟪u (some (i, true)), cv (some (i, true)) K⟫_ℂ + ⟪u (some (i, false)), cv (some (i, false)) K⟫_ℂ) ?_
    (fun F => green_core i F K) u
  have hc : ∀ c : Comp N, Continuous fun u : GS N => u c := fun c =>
    (PiLp.proj 2 (fun _ : Comp N => HN N) c : GS N →L[ℂ] HN N).continuous
  exact isClosed_eq ((hc _).inner continuous_const)
    (((hc _).inner continuous_const).add ((hc _).inner continuous_const))

/-- `⟪u, K⟫` in the form domain is `⟪u, (1 + ∑_i −y_i²Δ_i) K⟫` in the state space, for `K` in the core. -/
theorem inner_toQ (u : QN N) (K : Core N) : ⟪u, toQ K⟫_ℂ = ⟪embN N u, cv none K + ∑ i, lv i K⟫_ℂ := by
  rw [inner_QN', inner_add_right, inner_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (green_QN i u K).symm

theorem dense_toQ : DenseRange (toQ : Core N → QN N) := by
  intro u
  rw [Metric.mem_closure_iff]
  intro δ hδ
  have hu : (u : GS N) ∈ closure (LinearMap.range (gr (N := N)) : Set (GS N)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact u.2
  obtain ⟨_, ⟨F, rfl⟩, hF⟩ := Metric.mem_closure_iff.1 hu δ hδ
  exact ⟨toQ F, ⟨F, rfl⟩, hF⟩

/-- **The energy form is closable**: a vector of the form domain with zero function is zero. -/
theorem embN_injective : Function.Injective (embN N) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have h : ∀ v : QN N, ⟪u, v⟫_ℂ = 0 := fun v => by
    refine dense_toQ.induction_on (p := fun v => ⟪u, v⟫_ℂ = 0) v ?_ fun K => ?_
    · exact isClosed_eq (innerSL ℂ u).continuous continuous_const
    · rw [inner_toQ, hu, inner_zero_left]
  exact inner_self_eq_zero.1 (h u)

/-! ## 6. The energy controls the height -/

theorem enorm_Dx (i : Fin N) (F : (Fin N → ℂ) → ℂ) (z : Fin N → ℍ) :
    ‖Dx i F z‖ₑ = ENNReal.ofReal (z i).im * ‖px (sl F (cz z) i) ((z i).re, (z i).im)‖ₑ := by
  rw [Dx, enorm_mul]
  congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (z i).im_pos.le]

/-- **The height is bounded by the energy**: `4π² ∫ (y_i |F|)² ≤ ∫ |y_i ∂_{x_i} F|²` on the core. -/
theorem mass_core {F : (Fin N → ℂ) → ℂ} (h : IsCore F) (i : Fin N) :
    ENNReal.ofReal (4 * π ^ 2) * ∫⁻ z, (ENNReal.ofReal (z i).im * ‖F (cz z)‖ₑ) ^ 2 ∂muN N ≤
      ∫⁻ z, ‖Dx i F z‖ₑ ^ 2 ∂muN N := by
  have hm1 : Measurable fun z : Fin N → ℍ => (ENNReal.ofReal (z i).im * ‖F (cz z)‖ₑ) ^ 2 :=
    ((ENNReal.measurable_ofReal.comp (continuous_im.measurable.comp (measurable_pi_apply i))).mul
      (continuous_F h.c1).measurable.enorm).pow_const 2
  rw [← lintegral_const_mul _ hm1]
  refine lintegral_slice_le (hm1.const_mul _) ((continuous_Dx h.c1 i).measurable.enorm.pow_const 2) i fun z hz => ?_
  simp only [F_update, enorm_Dx, sl_update, Function.update_self]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact mass_tile (sl_contDiffOn h.c1 (cz_mem z) i) (h.walls i z hz)

/-- `4π² ∫ |F|² ≤ ∫ |y_i ∂_{x_i} F|²` on the core. -/
theorem norm_core {F : (Fin N → ℂ) → ℂ} (h : IsCore F) (i : Fin N) :
    ENNReal.ofReal (4 * π ^ 2) * ∫⁻ z, ‖F (cz z)‖ₑ ^ 2 ∂muN N ≤ ∫⁻ z, ‖Dx i F z‖ₑ ^ 2 ∂muN N := by
  have hm1 : Measurable fun z : Fin N → ℍ => ‖F (cz z)‖ₑ ^ 2 := (continuous_F h.c1).measurable.enorm.pow_const 2
  rw [← lintegral_const_mul _ hm1]
  refine lintegral_slice_le (hm1.const_mul _) ((continuous_Dx h.c1 i).measurable.enorm.pow_const 2) i fun z hz => ?_
  simp only [F_update, enorm_Dx, sl_update, Function.update_self]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact norm_tile (sl_contDiffOn h.c1 (cz_mem z) i) (h.walls i z hz)

end RH.GravityLaw.ManyPoints
