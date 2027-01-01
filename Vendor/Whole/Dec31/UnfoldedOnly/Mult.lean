import Vendor.Whole.Dec31.UnfoldedOnly.Smooth
import Vendor.Whole.Dec24.GravityLaw.UnfoldedFlow

/-!
# Multiplication by functions that a common relabelling does not change

Second file of the second half of Root II on the unfolded lattice. `HU N` are the states of `N + 1` points of the half plane, `QU N 1` the form domain, whose vectors have the components `u`, `∇u` and `d(z_i, z_{i+1}) u`.

* `bmul w`: multiplication of a state by a bounded continuous function.
* `Inv φ B`: a real `C²` function of the configuration, the same after a common relabelling, bounded with its gradient by `B`. **`mulQ`**: multiplication by it on the form domain, with the components given by the product rule (`mulQ_none`, `mulQ_grad`, `mulQ_gap`).
* `frm ε u v`: the form `∑ ⟪∇u, ∇v⟫ + ε ∑ ⟪d u, d v⟫`; `inner_MM`: the form of the evolution is `frm` plus the product of the states.
* **`frm_sq`**: `Re frm (φ²u, u) = frm (φu, φu) − ∑ ‖∇φ u‖²`. **`frm_im`**: `frm (φu, u) = (a real number) + ∑ ⟪∇φ u, ∇u⟫`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

-- As in `UnfoldedLattice.lean`.
attribute [-instance] Classical.decEq Classical.propDecidable

noncomputable section

namespace RH.GravityLaw.UnfoldedOnly

open MeasureTheory Set Filter UpperHalfPlane RH.BilliardBound RH.GravityLaw RH.GravityLaw.ManyPoints RH.GravityLaw.Root RH.GravityLaw.UnfoldedLattice RH.GravityLaw.UnfoldedFlow RH.GravityLaw.FormFlow

open scoped Topology InnerProductSpace ENNReal NNReal ComplexConjugate Real

variable {N : ℕ}

/-- The configurations of `N + 1` points. -/
abbrev Cf (N : ℕ) : Type := Fin (N + 1) → ℍ

/-! ## 1. Bounded multiplication on the states -/

theorem memLp_bmul (w : C(Cf N, ℂ)) {B : ℝ} (hw : ∀ z, ‖w z‖ ≤ B) (F : HU N) : MemLp (fun z => w z * F z) 2 (muU N) :=
  (Lp.memLp F).of_le_mul (c := B) (w.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable F))
    (ae_of_all _ fun z => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hw z) (norm_nonneg _))

/-- Multiplication by a continuous function bounded by `B`. -/
def bmul (w : C(Cf N, ℂ)) (B : ℝ) (hw : ∀ z, ‖w z‖ ≤ B) : HU N →L[ℂ] HU N :=
  LinearMap.mkContinuous
    { toFun := fun F => (memLp_bmul w hw F).toLp _
      map_add' := fun F G => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add F G] with z h
        rw [h]; simp only [Pi.add_apply]; ring
      map_smul' := fun c F => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c F] with z h
        rw [h]; simp only [Pi.smul_apply, smul_eq_mul]; ring } B fun F => by
      show ‖(memLp_bmul w hw F).toLp _‖ ≤ _
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_bmul w hw F).coeFn_toLp] with z h
      rw [h, norm_mul]
      exact mul_le_mul_of_nonneg_right (hw z) (norm_nonneg _)

theorem bmul_ae (w : C(Cf N, ℂ)) {B : ℝ} (hw : ∀ z, ‖w z‖ ≤ B) (F : HU N) : (bmul w B hw F : Cf N → ℂ) =ᵐ[muU N] fun z => w z * F z := (memLp_bmul w hw F).coeFn_toLp

theorem norm_bmul_le (w : C(Cf N, ℂ)) {B : ℝ} (hw : ∀ z, ‖w z‖ ≤ B) (F : HU N) : ‖bmul w B hw F‖ ≤ B * ‖F‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [bmul_ae w hw F] with z h
  rw [h, norm_mul]
  exact mul_le_mul_of_nonneg_right (hw z) (norm_nonneg _)

/-- A product of states as an integral. -/
theorem inner_int (F G : HU N) : ⟪F, G⟫_ℂ = ∫ z, conj (F z) * G z ∂muU N := UnfoldedLattice.inner_ae (Filter.EventuallyEq.refl _ _) (Filter.EventuallyEq.refl _ _)

/-- Real multiplications are symmetric. -/
theorem bmul_symm (w : C(Cf N, ℂ)) {B : ℝ} (hw : ∀ z, ‖w z‖ ≤ B) (hr : ∀ z, conj (w z) = w z) (F G : HU N) : ⟪bmul w B hw F, G⟫_ℂ = ⟪F, bmul w B hw G⟫_ℂ := by
  rw [UnfoldedLattice.inner_ae (bmul_ae w hw F) (Filter.EventuallyEq.refl _ _), UnfoldedLattice.inner_ae (Filter.EventuallyEq.refl _ _) (bmul_ae w hw G)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only [map_mul, hr]
  ring

/-! ## 2. Functions that a common relabelling does not change -/

/-- A real function of the configuration of class `C²`, the same after a common relabelling, bounded with its gradient at every point by `B`. -/
structure Inv (φ : Cf N → ℝ) (B : ℝ) : Prop where
  smooth : C2N fun z => (φ z : ℂ)
  inv : ∀ (g : W) (z : Cf N), φ (g • z) = φ z
  bd : ∀ z, |φ z| ≤ B
  grad : ∀ (i : Fin (N + 1)) (b : Bool) (z : Cf N), ‖DD (dir b) i (fun z => (φ z : ℂ)) z‖ ≤ B

variable {φ : Cf N → ℝ} {B : ℝ}

/-- The derivative of a real function is real. -/
theorem DD_real {ψ : Cf N → ℝ} (h : C1N fun z => (ψ z : ℂ)) (v : ℂ) (i : Fin (N + 1)) (z : Cf N) : conj (DD v i (fun z => (ψ z : ℂ)) z) = DD v i (fun z => (ψ z : ℂ)) z := by
  rw [← DD_star h]
  simp only [Complex.conj_ofReal]

theorem Inv.nonneg (h : Inv φ B) : 0 ≤ B := (abs_nonneg _).trans (h.bd fun _ => UpperHalfPlane.I)

/-- The function as a continuous function. -/
def Inv.fn (h : Inv φ B) : C(Cf N, ℂ) := ⟨fun z => (φ z : ℂ), h.smooth.c1.continuous⟩

/-- Its gradient at a point as a continuous function. -/
def Inv.gr (h : Inv φ B) (i : Fin (N + 1)) (b : Bool) : C(Cf N, ℂ) := ⟨DD (dir b) i fun z => (φ z : ℂ), h.smooth.c1.continuous_DD _ _⟩

theorem Inv.fn_le (h : Inv φ B) (z : Cf N) : ‖h.fn z‖ ≤ B := by
  show ‖(φ z : ℂ)‖ ≤ B
  rw [Complex.norm_real]; exact h.bd z

theorem Inv.fn_real (h : Inv φ B) (z : Cf N) : conj (h.fn z) = h.fn z := Complex.conj_ofReal _

theorem Inv.gr_real (h : Inv φ B) (i : Fin (N + 1)) (b : Bool) (z : Cf N) : conj (h.gr i b z) = h.gr i b z := DD_real h.smooth.c1 _ _ _

/-- The product with a function of the core is in the core. -/
theorem Inv.core (h : Inv φ B) (F : CoreU (N + 1)) : IsCoreU fun z => (φ z : ℂ) * F.1 z := by
  have hF : IsCoreU F.1 := F.2
  obtain ⟨K, hK, h1⟩ := hF.cpt
  refine ⟨ContDiffOn.mul h.smooth hF.smooth, fun g z => ?_, K, hK, fun z hz => h1 z fun h0 => hz (by rw [h0, mul_zero])⟩
  show (φ (g • z) : ℂ) * F.1 (g • z) = _ * ((φ z : ℂ) * F.1 z)
  rw [h.inv, show F.1 (g • z) = (chi g : ℂ) * F.1 z from hF.odd g z]; ring

/-- The product as a function of the core. -/
def Inv.mulC (h : Inv φ B) (F : CoreU (N + 1)) : CoreU (N + 1) := ⟨_, h.core F⟩

/-- Multiplication on the components. -/
def Inv.mulG (h : Inv φ B) : GSU N →L[ℂ] GSU N :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : CompU (N + 1) => HU N).symm.toContinuousLinearMap ∘L ContinuousLinearMap.pi fun c =>
    match c with
    | Sum.inl none => bmul h.fn B h.fn_le ∘L PiLp.proj 2 (fun _ : CompU (N + 1) => HU N) (Sum.inl none)
    | Sum.inl (some (i, b)) => bmul h.fn B h.fn_le ∘L PiLp.proj 2 (fun _ : CompU (N + 1) => HU N) (Sum.inl (some (i, b))) +
        bmul (h.gr i b) B (h.grad i b) ∘L PiLp.proj 2 (fun _ : CompU (N + 1) => HU N) (Sum.inl none)
    | Sum.inr i => bmul h.fn B h.fn_le ∘L PiLp.proj 2 (fun _ : CompU (N + 1) => HU N) (Sum.inr i)

theorem Inv.mulG_none (h : Inv φ B) (u : GSU N) : h.mulG u (Sum.inl none) = bmul h.fn B h.fn_le (u (Sum.inl none)) := rfl

theorem Inv.mulG_grad (h : Inv φ B) (u : GSU N) (i : Fin (N + 1)) (b : Bool) :
    h.mulG u (Sum.inl (some (i, b))) = bmul h.fn B h.fn_le (u (Sum.inl (some (i, b)))) + bmul (h.gr i b) B (h.grad i b) (u (Sum.inl none)) := rfl

theorem Inv.mulG_gap (h : Inv φ B) (u : GSU N) (i : Fin (N + 1)) : h.mulG u (Sum.inr i) = bmul h.fn B h.fn_le (u (Sum.inr i)) := rfl

theorem Inv.mulG_gr (h : Inv φ B) (F : CoreU (N + 1)) : h.mulG (grU 1 F) = grU 1 (h.mulC F) := by
  have hF : IsCoreU F.1 := F.2
  ext1 c
  show _ = cvU 1 c (h.mulC F)
  refine Lp.ext ?_
  rcases c with (_ | ⟨i, b⟩) | i
  · rw [h.mulG_none]
    filter_upwards [bmul_ae h.fn h.fn_le (grU 1 F (Sum.inl none)), cvU_ae 1 (Sum.inl none) F, cvU_ae 1 (Sum.inl none) (h.mulC F)] with z a b c
    rw [a, c, show (grU 1 F (Sum.inl none) : HU N) z = _ from b]; rfl
  · rw [h.mulG_grad]
    filter_upwards [Lp.coeFn_add (bmul h.fn B h.fn_le (grU 1 F (Sum.inl (some (i, b))))) (bmul (h.gr i b) B (h.grad i b) (grU 1 F (Sum.inl none))), bmul_ae h.fn h.fn_le (grU 1 F (Sum.inl (some (i, b)))), bmul_ae (h.gr i b) (h.grad i b) (grU 1 F (Sum.inl none)), cvU_ae 1 (Sum.inl none) F,
      cvU_ae 1 (Sum.inl (some (i, b))) F, cvU_ae 1 (Sum.inl (some (i, b))) (h.mulC F)] with z a b' c d e f
    rw [a, Pi.add_apply, b', c, f, show (grU 1 F (Sum.inl none) : HU N) z = _ from d, show (grU 1 F (Sum.inl (some (i, b))) : HU N) z = _ from e]
    show _ = DD (dir b) i (fun z => (φ z : ℂ) * F.1 z) z
    rw [DD_mul h.smooth.c1 hF.smooth.c1]
    show (φ z : ℂ) * DD (dir b) i F.1 z + DD (dir b) i (fun z => (φ z : ℂ)) z * F.1 z = _
    ring
  · rw [h.mulG_gap]
    filter_upwards [bmul_ae h.fn h.fn_le (grU 1 F (Sum.inr i)), cvU_ae 1 (Sum.inr i) F, cvU_ae 1 (Sum.inr i) (h.mulC F)] with z a b c
    rw [a, c, show (grU 1 F (Sum.inr i) : HU N) z = _ from b]
    show (φ z : ℂ) * (((√1 * gap i z : ℝ) : ℂ) * F.1 z) = ((√1 * gap i z : ℝ) : ℂ) * ((φ z : ℂ) * F.1 z)
    ring

theorem Inv.mulG_mem (h : Inv φ B) (u : QU N 1) : h.mulG (u : GSU N) ∈ QU N 1 := by
  refine QU_induction (P := fun u : GSU N => h.mulG u ∈ QU N 1) ?_ (fun F => ?_) u
  · exact (Submodule.isClosed_topologicalClosure _).preimage h.mulG.continuous
  · show h.mulG (grU 1 F) ∈ QU N 1
    rw [h.mulG_gr]; exact (toQU 1 (h.mulC F)).2

/-- **Multiplication on the form domain.** -/
def Inv.mulQ (h : Inv φ B) : QU N 1 →L[ℂ] QU N 1 := (h.mulG ∘L (QU N 1).subtypeL).codRestrict (QU N 1) h.mulG_mem

theorem Inv.mulQ_none (h : Inv φ B) (u : QU N 1) : embU N 1 (h.mulQ u) = bmul h.fn B h.fn_le (embU N 1 u) := rfl

theorem Inv.mulQ_grad (h : Inv φ B) (u : QU N 1) (i : Fin (N + 1)) (b : Bool) :
    (h.mulQ u : GSU N) (Sum.inl (some (i, b))) = bmul h.fn B h.fn_le ((u : GSU N) (Sum.inl (some (i, b)))) + bmul (h.gr i b) B (h.grad i b) (embU N 1 u) := rfl

theorem Inv.mulQ_gap (h : Inv φ B) (u : QU N 1) (i : Fin (N + 1)) : (h.mulQ u : GSU N) (Sum.inr i) = bmul h.fn B h.fn_le ((u : GSU N) (Sum.inr i)) := rfl

theorem Inv.mulQ_toQU (h : Inv φ B) (F : CoreU (N + 1)) : h.mulQ (toQU 1 F) = toQU 1 (h.mulC F) := Subtype.ext (h.mulG_gr F)

/-! ## 3. The form -/

/-- The gradient of a vector of the form domain. -/
def gradU (i : Fin (N + 1)) (b : Bool) : QU N 1 →L[ℂ] HU N := (PiLp.proj 2 (fun _ : CompU (N + 1) => HU N) (Sum.inl (some (i, b))) : GSU N →L[ℂ] HU N) ∘L (QU N 1).subtypeL

theorem gradU_apply (i : Fin (N + 1)) (b : Bool) (u : QU N 1) : gradU i b u = (u : GSU N) (Sum.inl (some (i, b))) := rfl

/-- **The form of the lattice at the coupling `ε`.** -/
def frm (ε : ℝ) (u v : QU N 1) : ℂ := ∑ i, ∑ b, ⟪gradU i b u, gradU i b v⟫_ℂ + ε * ∑ i, ⟪gapC N i u, gapC N i v⟫_ℂ

theorem inner_Q (u v : QU N 1) : ⟪u, v⟫_ℂ = ⟪embU N 1 u, embU N 1 v⟫_ℂ + ∑ i, ∑ b, ⟪gradU i b u, gradU i b v⟫_ℂ + ∑ i, ⟪gapC N i u, gapC N i v⟫_ℂ := by
  rw [Submodule.coe_inner, inner_GSU]
  simp only [Fintype.sum_bool]
  rfl

/-- The form of the evolution at the coupling `ε` is the product of the states plus `frm ε`. -/
theorem inner_MM (ε : ℝ) (u v : QU N 1) : ⟪u, pert (coupB N) (ε - 1) v⟫_ℂ = ⟪embU N 1 u, embU N 1 v⟫_ℂ + frm ε u v := by
  rw [inner_pert, inner_Q, inner_coupB, frm]
  push_cast
  ring

/-- The form of a vector with itself. -/
def en (ε : ℝ) (u : QU N 1) : ℝ := ∑ i, ∑ b, ‖gradU i b u‖ ^ 2 + ε * ∑ i, ‖gapC N i u‖ ^ 2

theorem frm_self (ε : ℝ) (u : QU N 1) : frm ε u u = (en ε u : ℂ) := by
  simp only [frm, en, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem en_nonneg {ε : ℝ} (hε : 0 ≤ ε) (u : QU N 1) : 0 ≤ en ε u := by unfold en; positivity

theorem en_le_Q (u : QU N 1) : ‖u‖ ^ 2 = ‖embU N 1 u‖ ^ 2 + en 1 u := by
  rw [norm_QU, energyU, en, one_mul]
  simp only [Fintype.sum_bool]
  rfl

/-- **The square of a multiplication**: what the gradient of the function costs. -/
theorem frm_sq (h : Inv φ B) (ε : ℝ) (u : QU N 1) :
    (frm ε (h.mulQ (h.mulQ u)) u).re = en ε (h.mulQ u) - ∑ i, ∑ b, ‖bmul (h.gr i b) B (h.grad i b) (embU N 1 u)‖ ^ 2 := by
  have e1 : ∀ i b, (⟪gradU i b (h.mulQ (h.mulQ u)), gradU i b u⟫_ℂ).re = ‖gradU i b (h.mulQ u)‖ ^ 2 - ‖bmul (h.gr i b) B (h.grad i b) (embU N 1 u)‖ ^ 2 := fun i b => by
    set p := bmul h.fn B h.fn_le (gradU i b u) with hp
    set d := bmul (h.gr i b) B (h.grad i b) (embU N 1 u) with hd
    have a1 : gradU i b (h.mulQ u) = p + d := rfl
    have a2 : gradU i b (h.mulQ (h.mulQ u)) = bmul h.fn B h.fn_le (p + d) + bmul (h.gr i b) B (h.grad i b) (bmul h.fn B h.fn_le (embU N 1 u)) := rfl
    have a3 : bmul (h.gr i b) B (h.grad i b) (bmul h.fn B h.fn_le (embU N 1 u)) = bmul h.fn B h.fn_le d := by
      refine Lp.ext ?_
      filter_upwards [bmul_ae (h.gr i b) (h.grad i b) (bmul h.fn B h.fn_le (embU N 1 u)), bmul_ae h.fn h.fn_le (embU N 1 u), bmul_ae h.fn h.fn_le d, bmul_ae (h.gr i b) (h.grad i b) (embU N 1 u)] with z k1 k2 k3 k4
      rw [k1, k2, k3, hd, k4]; ring
    rw [a2, a3, ← map_add, bmul_symm _ _ h.fn_real, ← hp, a1]
    have a4 := norm_add_sq (𝕜 := ℂ) p d
    have a5 : (⟪p + d + d, p⟫_ℂ).re = ‖p‖ ^ 2 + 2 * (⟪p, d⟫_ℂ).re := by
      rw [inner_add_left, inner_add_left, Complex.add_re, Complex.add_re, inner_self_eq_norm_sq_to_K, ← inner_conj_symm d p, Complex.conj_re]
      have : (((‖p‖ : ℝ) : ℂ) ^ 2).re = ‖p‖ ^ 2 := by norm_cast
      have k : (((RCLike.ofReal ‖p‖ : ℂ)) ^ 2).re = ‖p‖ ^ 2 := this
      rw [k]
      ring
    rw [a5, a4]
    show _ = ‖p‖ ^ 2 + 2 * (⟪p, d⟫_ℂ).re + ‖d‖ ^ 2 - ‖d‖ ^ 2
    ring
  have e2 : ∀ i, (⟪gapC N i (h.mulQ (h.mulQ u)), gapC N i u⟫_ℂ).re = ‖gapC N i (h.mulQ u)‖ ^ 2 := fun i => by
    have a1 : gapC N i (h.mulQ u) = bmul h.fn B h.fn_le (gapC N i u) := rfl
    have a2 : gapC N i (h.mulQ (h.mulQ u)) = bmul h.fn B h.fn_le (gapC N i (h.mulQ u)) := rfl
    rw [a2, bmul_symm _ _ h.fn_real, ← a1, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [frm, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum, en]
  simp only [Complex.re_sum, e1, e2, Finset.sum_sub_distrib]
  ring

/-- **One multiplication**: a real number and the product of the two gradients. -/
theorem frm_im (h : Inv φ B) (ε : ℝ) (u : QU N 1) :
    (frm ε (h.mulQ u) u).im = (∑ i, ∑ b, ⟪bmul (h.gr i b) B (h.grad i b) (embU N 1 u), gradU i b u⟫_ℂ).im := by
  have real : ∀ x : HU N, (⟪bmul h.fn B h.fn_le x, x⟫_ℂ).im = 0 := fun x => by
    have := bmul_symm h.fn h.fn_le h.fn_real x x
    rw [← inner_conj_symm x] at this
    exact Complex.conj_eq_iff_im.1 this.symm
  have e1 : ∀ i b, (⟪gradU i b (h.mulQ u), gradU i b u⟫_ℂ).im = (⟪bmul (h.gr i b) B (h.grad i b) (embU N 1 u), gradU i b u⟫_ℂ).im := fun i b => by
    have a1 : gradU i b (h.mulQ u) = bmul h.fn B h.fn_le (gradU i b u) + bmul (h.gr i b) B (h.grad i b) (embU N 1 u) := rfl
    rw [a1, inner_add_left, Complex.add_im, real, zero_add]
  have e2 : ∀ i, (⟪gapC N i (h.mulQ u), gapC N i u⟫_ℂ).im = 0 := fun i => real _
  rw [frm, Complex.add_im, Complex.im_ofReal_mul]
  simp only [Complex.im_sum, e1, e2, Finset.sum_const_zero, mul_zero, add_zero]

end RH.GravityLaw.UnfoldedOnly

#print axioms RH.GravityLaw.UnfoldedOnly.frm_sq
#print axioms RH.GravityLaw.UnfoldedOnly.frm_im
#print axioms RH.GravityLaw.UnfoldedOnly.inner_MM
