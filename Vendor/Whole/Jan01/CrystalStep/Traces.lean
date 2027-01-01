import Vendor.Whole.Dec23.TransferOperator.KernelTrace
import Vendor.Whole.Dec23.OneBox.Flux
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral

/-!
# Iterated kernels under a change of space, an average over a group, and a turn of order three

* `iter_pull`: a kernel that only sees the image of a measure preserving map has the iterates of the kernel on the image.
* **`iter_avK`**: a kernel averaged over a compact group of its symmetries has the averaged iterates.
* **`iter_ev`**: the same for a symmetry of order three: `ev` is the kernel on the states that the turn keeps.
* `iter_comp_path`: the iterates of `k ⋆ kᵗ` as one integral over both kinds of layer.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.CrystalStep

open MeasureTheory Filter Topology RH.TransferOperator RH.OneBox

section pull

variable {X X' : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  [TopologicalSpace X'] [CompactSpace X'] [SecondCountableTopology X'] [MeasurableSpace X'] [BorelSpace X'] {μ' : Measure X'} [IsProbabilityMeasure μ']

theorem int_pull {π : X → X'} (hπ : MeasurePreserving π μ μ') {f : X' → ℝ} (hf : Continuous f) : ∫ x, f (π x) ∂μ = ∫ y, f y ∂μ' := by
  rw [← hπ.map_eq, integral_map hπ.measurable.aemeasurable hf.aestronglyMeasurable]

theorem iter_pull {π : X → X'} (hπ : MeasurePreserving π μ μ') {K : C(X × X, ℝ)} {K' : C(X' × X', ℝ)} (h : ∀ x y, K (x, y) = K' (π x, π y)) (n : ℕ) (x y : X) :
    iter μ K n (x, y) = iter μ' K' n (π x, π y) := by
  induction n generalizing x with
  | zero => exact h x y
  | succ n ih =>
    show ∫ z, K (x, z) * iter μ K n (z, y) ∂μ = ∫ z, K' (π x, z) * iter μ' K' n (z, π y) ∂μ'
    simp only [h, ih]
    exact int_pull hπ (f := fun z => K' (π x, z) * iter μ' K' n (z, π y)) ((K'.continuous.comp (by fun_prop)).mul ((iter μ' K' n).continuous.comp (by fun_prop)))

end pull

section avg

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ] [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] {ν : Measure Γ} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]

/-- A group acting on the space by continuous measure preserving maps. -/
structure Act (μ : Measure X) (Γ : Type) [Group Γ] [TopologicalSpace Γ] where
  act : Γ → X → X
  cont : Continuous fun p : Γ × X => act p.1 p.2
  mp : ∀ g, MeasurePreserving (act g) μ μ
  mul : ∀ g h x, act g (act h x) = act (g * h) x
  one : ∀ x, act 1 x = x

variable (A : Act μ Γ)

theorem ci {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} [IsFiniteMeasure m] {f : Y → ℝ} (hf : Continuous f) :
    Integrable f m := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_int {Y Z : Type} [TopologicalSpace Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {m : Measure Y} [IsFiniteMeasure m]
    [TopologicalSpace Z] [FirstCountableTopology Z] [LocallyCompactSpace Z] {f : Z → Y → ℝ} (hf : Continuous fun p : Z × Y => f p.1 p.2) : Continuous fun z => ∫ y, f z y ∂m := by
  have h := continuous_parametric_integral_of_continuous (μ := m) (f := f) hf isCompact_univ
  simpa using h

/-- The kernel averaged over the group. -/
def avK (ν : Measure Γ) [IsProbabilityMeasure ν] (K : C(X × X, ℝ)) : C(X × X, ℝ) :=
  ⟨fun p => ∫ g, K (p.1, A.act g p.2) ∂ν, continuous_int (f := fun (p : X × X) g => K (p.1, A.act g p.2))
    (K.continuous.comp ((continuous_fst.comp continuous_fst).prodMk (A.cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))))⟩

theorem avK_apply (K : C(X × X, ℝ)) (x y : X) : avK A ν K (x, y) = ∫ g, K (x, A.act g y) ∂ν := rfl

variable {K : C(X × X, ℝ)}

theorem iter_inv (hK : ∀ g x y, K (A.act g x, A.act g y) = K (x, y)) (n : ℕ) (g : Γ) (x y : X) : iter μ K n (A.act g x, A.act g y) = iter μ K n (x, y) := by
  induction n generalizing x with
  | zero => exact hK g x y
  | succ n ih =>
    show ∫ z, K (A.act g x, z) * iter μ K n (z, A.act g y) ∂μ = ∫ z, K (x, z) * iter μ K n (z, y) ∂μ
    rw [← int_pull (A.mp g) (f := fun z => K (A.act g x, z) * iter μ K n (z, A.act g y)) ((K.continuous.comp (by fun_prop)).mul ((iter μ K n).continuous.comp (by fun_prop)))]
    simp only [hK, ih]

/-- **The iterates of the averaged kernel are the averaged iterates.** -/
theorem iter_avK (hK : ∀ g x y, K (A.act g x, A.act g y) = K (x, y)) (n : ℕ) (x y : X) : iter μ (avK A ν K) n (x, y) = ∫ g, iter μ K n (x, A.act g y) ∂ν := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hKc := K.continuous
    have hIc := (iter μ K n).continuous
    have hAc := A.cont
    set J : X → ℝ := fun z => ∫ h, iter μ K n (z, A.act h y) ∂ν with hJ
    have hJc : Continuous J := continuous_int (f := fun z h => iter μ K n (z, A.act h y)) (hIc.comp (continuous_fst.prodMk (hAc.comp (continuous_snd.prodMk continuous_const))))
    have hJi : ∀ g z, J (A.act g z) = J z := fun g z => by
      have h1 : ∀ h, iter μ K n (A.act g z, A.act h y) = iter μ K n (z, A.act (g⁻¹ * h) y) := fun h => by
        rw [← iter_inv A hK n g⁻¹ (A.act g z), A.mul, A.mul, inv_mul_cancel, A.one]
      simp only [hJ, h1]
      exact integral_mul_left_eq_self (fun h => iter μ K n (z, A.act h y)) g⁻¹
    show ∫ z, (∫ g, K (x, A.act g z) ∂ν) * iter μ (avK A ν K) n (z, y) ∂μ = _
    simp only [ih]
    have e1 : ∀ z, (∫ g, K (x, A.act g z) ∂ν) * J z = ∫ g, K (x, A.act g z) * J z ∂ν := fun z => (integral_mul_const _ _).symm
    have e2 : ∫ z, (∫ g, K (x, A.act g z) ∂ν) * J z ∂μ = ∫ g, ∫ z, K (x, A.act g z) * J z ∂μ ∂ν := by
      simp only [e1]
      refine integral_integral_swap (ci ?_)
      exact (hKc.comp (continuous_const.prodMk (hAc.comp (continuous_snd.prodMk continuous_fst)))).mul (hJc.comp continuous_fst)
    have e3 : ∀ g, ∫ z, K (x, A.act g z) * J z ∂μ = ∫ z, K (x, z) * J z ∂μ := fun g => by
      rw [← int_pull (A.mp g) (f := fun z => K (x, z) * J z) ((hKc.comp (by fun_prop)).mul hJc)]
      simp only [hJi]
    have e4 : ∫ z, K (x, z) * J z ∂μ = ∫ h, ∫ z, K (x, z) * iter μ K n (z, A.act h y) ∂μ ∂ν := by
      have : ∀ z, K (x, z) * J z = ∫ h, K (x, z) * iter μ K n (z, A.act h y) ∂ν := fun z => (integral_const_mul _ _).symm
      simp only [this]
      refine integral_integral_swap (ci ?_)
      exact (hKc.comp (continuous_const.prodMk continuous_fst)).mul (hIc.comp (continuous_fst.prodMk (hAc.comp (continuous_snd.prodMk continuous_const))))
    show ∫ z, (∫ g, K (x, A.act g z) ∂ν) * J z ∂μ = ∫ h, ∫ z, K (x, z) * iter μ K n (z, A.act h y) ∂μ ∂ν
    rw [e2]
    simp only [e3]
    rw [integral_const, probReal_univ, one_smul, e4]

end avg

/-! ## A turn of order three -/

section turn

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A symmetry of order three. -/
structure Turn3 (μ : Measure X) (K : C(X × X, ℝ)) where
  t : ZMod 3 → X → X
  cont : ∀ k, Continuous (t k)
  mp : ∀ k, MeasurePreserving (t k) μ μ
  add : ∀ k l x, t k (t l x) = t (k + l) x
  zero : ∀ x, t 0 x = x
  inv : ∀ k x y, K (t k x, t k y) = K (x, y)

variable {K : C(X × X, ℝ)} (τ : Turn3 μ K)

/-- The kernel on the states that the turn keeps. -/
def Turn3.ev : C(X × X, ℝ) := ⟨fun p => (∑ k, K (p.1, τ.t k p.2)) / 3, by
  have := τ.cont
  have hK := K.continuous
  exact (continuous_finsetSum _ fun k _ => hK.comp (continuous_fst.prodMk ((τ.cont k).comp continuous_snd))).div_const _⟩

theorem Turn3.ev_apply (x y : X) : τ.ev (x, y) = (∑ k, K (x, τ.t k y)) / 3 := rfl

theorem Turn3.iter_inv (n : ℕ) (k : ZMod 3) (x y : X) : iter μ K n (τ.t k x, τ.t k y) = iter μ K n (x, y) := by
  induction n generalizing x with
  | zero => exact τ.inv k x y
  | succ n ih =>
    show ∫ z, K (τ.t k x, z) * iter μ K n (z, τ.t k y) ∂μ = ∫ z, K (x, z) * iter μ K n (z, y) ∂μ
    rw [← int_pull (τ.mp k) (f := fun z => K (τ.t k x, z) * iter μ K n (z, τ.t k y)) ((K.continuous.comp (by fun_prop)).mul ((iter μ K n).continuous.comp (by fun_prop)))]
    simp only [τ.inv, ih]

/-- **The iterates on the states that the turn keeps.** -/
theorem Turn3.iter_ev (n : ℕ) (x y : X) : iter μ τ.ev n (x, y) = (∑ k, iter μ K n (x, τ.t k y)) / 3 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hKc := K.continuous
    have hIc := (iter μ K n).continuous
    set J : X → ℝ := fun z => (∑ k, iter μ K n (z, τ.t k y)) / 3 with hJ
    have hJc : Continuous J := (continuous_finsetSum _ fun k _ => hIc.comp (by fun_prop)).div_const _
    have hJi : ∀ l z, J (τ.t l z) = J z := fun l z => by
      have h1 : ∀ k, iter μ K n (τ.t l z, τ.t k y) = iter μ K n (z, τ.t (-l + k) y) := fun k => by
        rw [← τ.iter_inv n (-l) (τ.t l z), τ.add, τ.add, neg_add_cancel, τ.zero]
      simp only [hJ, h1]
      exact congrArg (· / 3) (Equiv.sum_comp (Equiv.addLeft (-l)) fun k => iter μ K n (z, τ.t k y))
    show ∫ z, ((∑ k, K (x, τ.t k z)) / 3) * iter μ τ.ev n (z, y) ∂μ = (∑ k, ∫ z, K (x, z) * iter μ K n (z, τ.t k y) ∂μ) / 3
    simp only [ih]
    have c1 : ∀ k, Continuous fun z => K (x, τ.t k z) * J z := fun k => (hKc.comp (continuous_const.prodMk (τ.cont k))).mul hJc
    have e1 : ∀ z, ((∑ k, K (x, τ.t k z)) / 3) * J z = (∑ k, K (x, τ.t k z) * J z) / 3 := fun z => by rw [div_mul_eq_mul_div, Finset.sum_mul]
    have e3 : ∀ k, ∫ z, K (x, τ.t k z) * J z ∂μ = ∫ z, K (x, z) * J z ∂μ := fun k => by
      rw [← int_pull (τ.mp k) (f := fun z => K (x, z) * J z) ((hKc.comp (by fun_prop)).mul hJc)]
      simp only [hJi]
    have e4 : ∫ z, K (x, z) * J z ∂μ = (∑ k, ∫ z, K (x, z) * iter μ K n (z, τ.t k y) ∂μ) / 3 := by
      have h1 : ∀ z, K (x, z) * J z = (∑ k, K (x, z) * iter μ K n (z, τ.t k y)) / 3 := fun z => by rw [hJ]; simp only; rw [mul_div_assoc', Finset.mul_sum]
      simp only [h1]
      have hc : ∀ k ∈ (Finset.univ : Finset (ZMod 3)), Integrable (fun z => K (x, z) * iter μ K n (z, τ.t k y)) μ := fun k _ =>
        ci ((hKc.comp (by fun_prop : Continuous fun z => (x, z))).mul (hIc.comp (by fun_prop : Continuous fun z => (z, τ.t k y))))
      rw [integral_div, integral_finsetSum _ hc]
    show ∫ z, ((∑ k, K (x, τ.t k z)) / 3) * J z ∂μ = _
    simp only [e1]
    rw [integral_div, integral_finsetSum _ fun k _ => ci (c1 k)]
    simp only [e3]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, e4]; push_cast; ring

end turn

/-! ## Both kinds of layer -/

section both

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- **The iterates of a step forward and a step back**, as one integral over the layers of both kinds. -/
theorem iter_comp_path (k : C(X × X, ℝ)) (m : ℕ) (x y : X) :
    iter μ (comp μ k (swapKer k)) m (x, y) = ∫ z : Fin m → X, ∫ v : Fin (m + 1) → X,
      ∏ t, (k ((Fin.cons x z : Fin (m + 1) → X) t, v t) * k ((Fin.snoc z y : Fin (m + 1) → X) t, v t)) ∂(Measure.pi fun _ => μ) ∂(Measure.pi fun _ => μ) := by
  rw [← integral_path]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [path_eq_prod, integral_fintype_prod_eq_prod (𝕜 := ℝ) fun (t : Fin (m + 1)) (v : X) => k ((Fin.cons x z : Fin (m + 1) → X) t, v) * k ((Fin.snoc z y : Fin (m + 1) → X) t, v)]
  rfl

end both

end RH.CrystalStep
