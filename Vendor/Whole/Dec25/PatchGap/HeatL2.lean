import Vendor.Whole.Dec25.PatchGap.PatchCriterion
import Vendor.Whole.Dec25.SpectralWeight.HeatBath
import Vendor.Whole.Dec23.TransferOperator.KernelChain

/-!
# The heat-bath means as projections, and the decay of a covariance from the patches

`G` a compact space with a probability measure `ν`, `I` a finite set, `ρ > 0` a continuous weight on `I → G`.

* `emb ρ f`: the class of `f √ρ` in `L²` of the product measure, so `⟪emb f, emb g⟫ = ∫ f g ρ`. `Kf ρ i`: the closure of the classes
  of the functions that do not read the site `i`.
* **`loss_emb`**: the projection off `Kf ρ i` sends the class of `f` to the class of `f - flip i f` (`flip`: `HeatBath.lean`).
* `emb_dense`; `flip_comm`, **`loss_comm`**: two sites between which the weight factorises have commuting projections.
* **`emb_orth_ker`**: a function of mean zero is orthogonal to the common kernel.
* `PatchLoss ρ S δ`: the patch inequality for continuous functions. `patch_of_loss`: it holds on all of `L²`.
* **`cov_decay`**: with a depth `t i` of the sites, interactions between depths that differ by at most one, and losses adding up to `s < 1`
  through each site: a function `h` of the depths `≤ 1` and a function `ψ` of the depth `n` alone, of mean zero, have
  `(∫ h ψ ρ)² ≤ ∫ h² ρ · q^{n-1} ∫ ψ² ρ`, `q = g²/(g² + 1 - s)`. The number of sites does not enter.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchGap

open MeasureTheory Function Finset R35.Block RH.SpectralWeight RH.TransferOperator
open scoped InnerProductSpace

theorem mem_of_loss {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (K : ι → Submodule ℝ E) (i : ι)
    (hK : IsClosed (K i : Set E)) {y : E} (h : lossMap K i y = 0) : y ∈ K i := by
  have h3 := ((K i)ᗮ.starProjection_apply_eq_zero_iff).1 h
  rwa [Submodule.orthogonal_orthogonal_eq_closure, hK.submodule_topologicalClosure_eq] at h3

variable {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν] {I : Type*} [Fintype I] [DecidableEq I]

/-- The product measure. -/
abbrev pr (I : Type*) [Fintype I] : Measure (I → G) := Measure.pi fun _ : I => ν

/-- A positive continuous weight. -/
structure Wt (G I : Type*) [TopologicalSpace G] where
  w : C(I → G, ℝ)
  pos : ∀ z, 0 < w z

variable (ρ : Wt G I)

theorem int_c {f : (I → G) → ℝ} (hf : Continuous f) : Integrable f (pr ν I) := integrable_cont _ hf

/-- The square root of the weight. -/
def rt : C(I → G, ℝ) := ⟨fun z => Real.sqrt (ρ.w z), Real.continuous_sqrt.comp ρ.w.continuous⟩

theorem rt_sq (z : I → G) : rt ρ z * rt ρ z = ρ.w z := Real.mul_self_sqrt (ρ.pos z).le

theorem rt_pos (z : I → G) : 0 < rt ρ z := Real.sqrt_pos.2 (ρ.pos z)

/-- The class of `f √ρ`. -/
def emb : C(I → G, ℝ) →ₗ[ℝ] L2 (pr ν I) where
  toFun f := cls (pr ν I) (f * rt ρ)
  map_add' f g := by unfold cls; rw [add_mul, map_add]
  map_smul' c f := by unfold cls; rw [smul_mul_assoc, map_smul]; rfl

theorem emb_apply (f : C(I → G, ℝ)) : emb ν ρ f = cls (pr ν I) (f * rt ρ) := rfl

theorem inner_emb (f g : C(I → G, ℝ)) : ⟪emb ν ρ f, emb ν ρ g⟫_ℝ = ∫ z, f z * g z * ρ.w z ∂pr ν I := by
  rw [emb_apply, emb_apply, inner_cls]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show f z * rt ρ z * (g z * rt ρ z) = f z * g z * ρ.w z
  rw [← rt_sq]; ring

theorem norm_emb_sq (f : C(I → G, ℝ)) : ‖emb ν ρ f‖ ^ 2 = ∫ z, f z ^ 2 * ρ.w z ∂pr ν I := by
  rw [← real_inner_self_eq_norm_sq, inner_emb]
  simp only [sq]

/-- The classes are dense. -/
theorem emb_dense : DenseRange (emb ν ρ) := by
  have h : DenseRange fun f : C(I → G, ℝ) => cls (pr ν I) f := ContinuousMap.toLp_denseRange ℝ (pr ν I) ℝ (by norm_num)
  refine h.mono ?_
  rintro _ ⟨f, rfl⟩
  refine ⟨⟨fun z => f z / rt ρ z, f.continuous.div (rt ρ).continuous fun z => (rt_pos ρ z).ne'⟩, ?_⟩
  rw [emb_apply]
  congr 1
  ext z
  exact div_mul_cancel₀ _ (rt_pos ρ z).ne'

/-! ## The projections -/

/-- `f` does not read the site `i`. -/
def Free (i : I) (f : (I → G) → ℝ) : Prop := ∀ z g, f (update z i g) = f z

/-- The functions that do not read the site `i`. -/
def FreeS (i : I) : Submodule ℝ C(I → G, ℝ) where
  carrier := {f | Free i f}
  add_mem' {a b} ha hb z g := by
    show a _ + b _ = a _ + b _
    rw [ha z g, hb z g]
  zero_mem' _ _ := rfl
  smul_mem' c f hf z g := by
    show c * f _ = c * f _
    rw [hf z g]

/-- The closed subspace of the site `i`. -/
def Kf (i : I) : Submodule ℝ (L2 (pr ν I)) := ((FreeS i).map (emb ν ρ)).topologicalClosure

/-- The flip on continuous functions. -/
def fl (i : I) (f : C(I → G, ℝ)) : C(I → G, ℝ) := ⟨flip ν ρ.w i f, flip_cont ν ρ.w.continuous ρ.pos i f.continuous⟩

theorem fl_apply (i : I) (f : C(I → G, ℝ)) (z : I → G) :
    fl ν ρ i f z = (∫ g, f (update z i g) * ρ.w (update z i g) ∂ν) / ∫ g, ρ.w (update z i g) ∂ν := rfl

theorem fl_free (i : I) (f : C(I → G, ℝ)) : Free i (fl ν ρ i f) := fun z g => by
  rw [fl_apply, fl_apply]; simp only [update_idem]

theorem mass_pos (i : I) (z : I → G) : 0 < ∫ g, ρ.w (update z i g) ∂ν :=
  int_pos ν (ρ.w.continuous.comp (cont_update i z)) fun _ => ρ.pos _

/-- A flip does not change a function that does not read the site. -/
theorem fl_of_free {i : I} {f : C(I → G, ℝ)} (hf : Free i f) : fl ν ρ i f = f := by
  ext z
  rw [fl_apply]
  simp only [hf z]
  rw [integral_const_mul, mul_div_assoc, div_self (mass_pos ν ρ i z).ne', mul_one]

/-- **The mean equation of a flip**, against a function that does not read the site. -/
theorem fl_pair (i : I) (f h : C(I → G, ℝ)) (hh : Free i h) :
    ∫ z, h z * fl ν ρ i f z * ρ.w z ∂pr ν I = ∫ z, h z * f z * ρ.w z ∂pr ν I := by
  have c1 : Continuous fun z => h z * fl ν ρ i f z * ρ.w z := by fun_prop
  have c2 : Continuous fun z => h z * f z * ρ.w z := by fun_prop
  rw [YMIRBasin.ConcreteLink.integral_pi_update (fun _ : I => ν) _ (int_c ν c1) i,
    YMIRBasin.ConcreteLink.integral_pi_update (fun _ : I => ν) _ (int_c ν c2) i]
  congr 1; funext z
  simp only [hh z, fl_free ν ρ i f z, mul_assoc]
  rw [integral_const_mul, integral_const_mul, integral_const_mul]
  congr 1
  rw [fl_apply]
  exact div_mul_cancel₀ _ (mass_pos ν ρ i z).ne'

theorem emb_mem {i : I} {f : C(I → G, ℝ)} (hf : Free i f) : emb ν ρ f ∈ Kf ν ρ i :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem (show f ∈ FreeS i from hf))

theorem emb_sub_orth (i : I) (f : C(I → G, ℝ)) : emb ν ρ (f - fl ν ρ i f) ∈ (Kf ν ρ i)ᗮ := by
  unfold Kf
  rw [Submodule.orthogonal_closure]
  rintro _ ⟨h, hh, rfl⟩
  rw [inner_emb]
  have h1 := fl_pair ν ρ i f h hh
  have c1 : Continuous fun z => h z * f z * ρ.w z := by fun_prop
  have c2 : Continuous fun z => h z * fl ν ρ i f z * ρ.w z := by fun_prop
  have e : ∀ z, h z * (f - fl ν ρ i f) z * ρ.w z = h z * f z * ρ.w z - h z * fl ν ρ i f z * ρ.w z := fun z => by
    show h z * (f z - fl ν ρ i f z) * ρ.w z = _
    ring
  simp only [e]
  rw [integral_sub (int_c ν c1) (int_c ν c2), h1, sub_self]

/-- **The projection off the site `i`** is `f ↦ f - flip i f`. -/
theorem loss_emb (i : I) (f : C(I → G, ℝ)) : lossMap (Kf ν ρ) i (emb ν ρ f) = emb ν ρ (f - fl ν ρ i f) := by
  have h1 : lossMap (Kf ν ρ) i (emb ν ρ (fl ν ρ i f)) = 0 := loss_zero _ i (emb_mem ν ρ (fl_free ν ρ i f))
  have h2 : lossMap (Kf ν ρ) i (emb ν ρ (f - fl ν ρ i f)) = emb ν ρ (f - fl ν ρ i f) :=
    ((Kf ν ρ i)ᗮ.starProjection_eq_self_iff).2 (emb_sub_orth ν ρ i f)
  rw [map_sub, map_sub, h1, sub_zero] at h2
  rw [h2, map_sub]

theorem keep_emb (i : I) (f : C(I → G, ℝ)) : keep (Kf ν ρ) i (emb ν ρ f) = emb ν ρ (fl ν ρ i f) := by
  rw [keep_apply, loss_emb, map_sub, sub_sub_cancel]

/-! ## Sites that commute -/

/-- The weight factorises between the sites `i` and `j`. -/
def Splits (i j : I) : Prop :=
  ∀ z g h, ρ.w (update (update z i g) j h) * ρ.w z = ρ.w (update z i g) * ρ.w (update z j h)

theorem fl_fl {i j : I} (hij : i ≠ j) (hs : Splits ρ i j) (f : C(I → G, ℝ)) (z : I → G) :
    fl ν ρ i (fl ν ρ j f) z =
      (∫ g, ∫ h, f (update (update z i g) j h) * (ρ.w (update z i g) * ρ.w (update z j h)) ∂ν ∂ν) /
        ((∫ g, ρ.w (update z i g) ∂ν) * ∫ h, ρ.w (update z j h) ∂ν) := by
  have hz := (ρ.pos z).ne'
  have hB := (mass_pos ν ρ j z).ne'
  have e : ∀ g, fl ν ρ j f (update z i g) * ρ.w (update z i g) =
      (∫ h, f (update (update z i g) j h) * (ρ.w (update z i g) * ρ.w (update z j h)) ∂ν) / ∫ h, ρ.w (update z j h) ∂ν := fun g => by
    have hr : ∀ h, ρ.w (update (update z i g) j h) = ρ.w (update z i g) / ρ.w z * ρ.w (update z j h) := fun h => by
      rw [div_mul_eq_mul_div, eq_div_iff hz]; exact hs z g h
    have hg := (ρ.pos (update z i g)).ne'
    rw [fl_apply]
    simp only [hr]
    rw [integral_const_mul]
    have e1 : ∀ h, f (update (update z i g) j h) * (ρ.w (update z i g) / ρ.w z * ρ.w (update z j h)) =
        1 / ρ.w z * (f (update (update z i g) j h) * (ρ.w (update z i g) * ρ.w (update z j h))) := fun h => by field_simp
    simp only [e1]
    rw [integral_const_mul]
    generalize (∫ h, f (update (update z i g) j h) * (ρ.w (update z i g) * ρ.w (update z j h)) ∂ν) = A
    field_simp
  rw [fl_apply]
  simp only [e]
  rw [integral_div, div_div, mul_comm (∫ h, ρ.w (update z j h) ∂ν)]

theorem fl_comm {i j : I} (hij : i ≠ j) (hs : Splits ρ i j) (hs' : Splits ρ j i) (f : C(I → G, ℝ)) :
    fl ν ρ i (fl ν ρ j f) = fl ν ρ j (fl ν ρ i f) := by
  ext z
  rw [fl_fl ν ρ hij hs, fl_fl ν ρ hij.symm hs', mul_comm (∫ h, ρ.w (update z j h) ∂ν)]
  congr 1
  have hc : Continuous fun p : G × G => f (update (update z i p.1) j p.2) * (ρ.w (update z i p.1) * ρ.w (update z j p.2)) := by
    have c2 : Continuous fun p : G × G => update z i p.1 := (cont_update i z).comp continuous_fst
    have c3 : Continuous fun p : G × G => update z j p.2 := (cont_update j z).comp continuous_snd
    have c1 : Continuous fun p : G × G => update (update z i p.1) j p.2 :=
      Continuous.update (A := fun _ : I => G) c2 j continuous_snd
    exact (f.continuous.comp c1).mul ((ρ.w.continuous.comp c2).mul (ρ.w.continuous.comp c3))
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun h => integral_congr_ae (Filter.Eventually.of_forall fun g => ?_))
  simp only
  rw [update_comm hij, mul_comm (ρ.w (update z i g))]

/-- **Sites between which the weight factorises have commuting projections.** -/
theorem loss_comm {i j : I} (hij : i ≠ j) (hs : Splits ρ i j) (hs' : Splits ρ j i) (x : L2 (pr ν I)) :
    lossMap (Kf ν ρ) j (lossMap (Kf ν ρ) i x) = lossMap (Kf ν ρ) i (lossMap (Kf ν ρ) j x) := by
  refine (emb_dense ν ρ).induction_on (p := fun x => lossMap (Kf ν ρ) j (lossMap (Kf ν ρ) i x) =
    lossMap (Kf ν ρ) i (lossMap (Kf ν ρ) j x)) x (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  have h := fl_comm ν ρ hij hs hs' f
  have hk : ∀ (i : I) (a b : C(I → G, ℝ)), emb ν ρ (fl ν ρ i (a - b)) = emb ν ρ (fl ν ρ i a) - emb ν ρ (fl ν ρ i b) := fun i a b => by
    rw [← keep_emb, map_sub, map_sub, keep_emb, keep_emb]
  rw [loss_emb, loss_emb, loss_emb, loss_emb]
  simp only [map_sub, hk, h]
  abel

theorem loss_pair_nonneg {i j : I} (hij : i ≠ j) (hs : Splits ρ i j) (hs' : Splits ρ j i) (x : L2 (pr ν I)) :
    0 ≤ ⟪lossMap (Kf ν ρ) i x, lossMap (Kf ν ρ) j x⟫_ℝ := by
  have e : ⟪lossMap (Kf ν ρ) i x, lossMap (Kf ν ρ) j x⟫_ℝ = ‖lossMap (Kf ν ρ) i (lossMap (Kf ν ρ) j x)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have s : ∀ (k : I) (a b : L2 (pr ν I)), ⟪lossMap (Kf ν ρ) k a, b⟫_ℝ = ⟪a, lossMap (Kf ν ρ) k b⟫_ℝ := fun k a b =>
      (Kf ν ρ k)ᗮ.starProjection_isSymmetric a b
    calc _ = ⟪x, lossMap (Kf ν ρ) i (lossMap (Kf ν ρ) j x)⟫_ℝ := s _ _ _
      _ = ⟪x, lossMap (Kf ν ρ) j (lossMap (Kf ν ρ) i (lossMap (Kf ν ρ) j x))⟫_ℝ := by
          rw [loss_comm ν ρ hij hs hs', loss_idem]
      _ = ⟪lossMap (Kf ν ρ) j x, lossMap (Kf ν ρ) i (lossMap (Kf ν ρ) j x)⟫_ℝ := (s _ _ _).symm
      _ = ⟪lossMap (Kf ν ρ) j x, lossMap (Kf ν ρ) i (lossMap (Kf ν ρ) i (lossMap (Kf ν ρ) j x))⟫_ℝ := by rw [loss_idem]
      _ = _ := (s _ _ _).symm
  rw [e]; exact sq_nonneg _

/-! ## The common kernel -/

/-- The plain average over the site `i`. -/
def av (i : I) (f : C(I → G, ℝ)) : C(I → G, ℝ) := ⟨fun z => ∫ g, f (update z i g) ∂ν, cont_integral_update ν i f.continuous⟩

theorem av_free (i : I) (f : C(I → G, ℝ)) : Free i (av ν i f) := fun z g => by
  show ∫ h, f (update (update z i g) i h) ∂ν = ∫ h, f (update z i h) ∂ν
  simp only [update_idem]

theorem av_keeps {i j : I} {f : C(I → G, ℝ)} (hf : Free j f) : Free j (av ν i f) := fun z g => by
  by_cases h : j = i
  · subst h; exact av_free ν _ f z g
  · show ∫ h, f (update (update z j g) i h) ∂ν = ∫ h, f (update z i h) ∂ν
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    show f (update (update z j g) i k) = f (update z i k)
    rw [update_comm h]; exact hf _ _

theorem integral_av (i : I) (f : C(I → G, ℝ)) : ∫ z, av ν i f z ∂pr ν I = ∫ z, f z ∂pr ν I :=
  (YMIRBasin.ConcreteLink.integral_pi_update (fun _ : I => ν) (fun z => f z) (int_c ν f.continuous) i).symm

/-- `g / ρ`. -/
def ov' (g : C(I → G, ℝ)) : C(I → G, ℝ) := ⟨fun z => g z / ρ.w z, g.continuous.div ρ.w.continuous fun z => (ρ.pos z).ne'⟩

theorem pair_av {i : I} {y : L2 (pr ν I)} (hy : y ∈ Kf ν ρ i) (g : C(I → G, ℝ)) :
    ⟪emb ν ρ (ov' ρ g), y⟫_ℝ = ⟪emb ν ρ (ov' ρ (av ν i g)), y⟫_ℝ := by
  have hcl : IsClosed {y : L2 (pr ν I) | ⟪emb ν ρ (ov' ρ g), y⟫_ℝ = ⟪emb ν ρ (ov' ρ (av ν i g)), y⟫_ℝ} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ hcl hy
  rintro _ ⟨f, hf, rfl⟩
  show ⟪emb ν ρ (ov' ρ g), emb ν ρ f⟫_ℝ = ⟪emb ν ρ (ov' ρ (av ν i g)), emb ν ρ f⟫_ℝ
  rw [inner_emb, inner_emb]
  have e : ∀ (g : C(I → G, ℝ)) (z : I → G), ov' ρ g z * f z * ρ.w z = g z * f z := fun g z => by
    show g z / ρ.w z * f z * ρ.w z = _
    have := (ρ.pos z).ne'
    field_simp
  simp only [e]
  have c1 : Continuous fun z => g z * f z := by fun_prop
  have c2 : Continuous fun z => av ν i g z * f z := by fun_prop
  rw [YMIRBasin.ConcreteLink.integral_pi_update (fun _ : I => ν) _ (int_c ν c1) i,
    YMIRBasin.ConcreteLink.integral_pi_update (fun _ : I => ν) _ (int_c ν c2) i]
  congr 1; funext z
  have hf' : Free i f := hf
  simp only [hf' z, av_free ν i g z]
  rw [integral_mul_const, integral_const, probReal_univ, one_smul]
  rfl

/-- **A function of mean zero is orthogonal to the common kernel.** -/
theorem emb_orth_ker (f : C(I → G, ℝ)) (hf : ∫ z, f z * ρ.w z ∂pr ν I = 0) :
    emb ν ρ f ∈ (LinearMap.ker (generator (Kf ν ρ)).toLinearMap)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro y hy
  have hy0 : ∑ i, ‖lossMap (Kf ν ρ) i y‖ ^ 2 = 0 := by
    rw [← energy]
    have : generator (Kf ν ρ) y = 0 := hy
    rw [this, inner_zero_right]
  have hyK : ∀ i, y ∈ Kf ν ρ i := fun i => by
    have h1 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 hy0 i (mem_univ i)
    exact mem_of_loss (Kf ν ρ) i (Submodule.isClosed_topologicalClosure _) (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1))
  -- average over the sites one after the other
  have key : ∀ l : List I, ∃ g : C(I → G, ℝ), (∀ i ∈ l, Free i g) ∧ ∫ z, g z ∂pr ν I = 0 ∧
      ⟪emb ν ρ f, y⟫_ℝ = ⟪emb ν ρ (ov' ρ g), y⟫_ℝ := by
    intro l
    induction l with
    | nil =>
      refine ⟨f * ρ.w, by simp, hf, ?_⟩
      congr 2
      ext z
      show f z = f z * ρ.w z / ρ.w z
      rw [mul_div_cancel_right₀ _ (ρ.pos z).ne']
    | cons i l ih =>
      obtain ⟨g, h1, h2, h3⟩ := ih
      refine ⟨av ν i g, fun j hj => ?_, by rw [integral_av, h2], by rw [h3, pair_av ν ρ (hyK i)]⟩
      rcases List.mem_cons.1 hj with rfl | hj
      · exact av_free ν _ g
      · exact av_keeps ν (h1 j hj)
  obtain ⟨g, h1, h2, h3⟩ := key univ.toList
  have hconst : ∀ z z', g z = g z' := fun z z' => by
    have h : ∀ T : Finset I, g (T.piecewise z' z) = g z := by
      intro T
      induction T using Finset.induction_on with
      | empty => rw [piecewise_empty]
      | insert a T _ ih => rw [piecewise_insert, h1 a (mem_toList.2 (mem_univ a)), ih]
    have := h univ
    rw [piecewise_univ] at this
    exact this.symm
  have hg0 : g = 0 := by
    ext z
    have e : ∀ z', g z' = g z := fun z' => hconst z' z
    simp only [e] at h2
    simpa using h2
  rw [h3, hg0]
  have : ov' ρ (0 : C(I → G, ℝ)) = 0 := by ext z; show (0 : ℝ) / ρ.w z = 0; simp
  rw [this, map_zero, inner_zero_left]

end RH.PatchGap

#print axioms RH.PatchGap.loss_emb
#print axioms RH.PatchGap.loss_comm
#print axioms RH.PatchGap.emb_orth_ker
