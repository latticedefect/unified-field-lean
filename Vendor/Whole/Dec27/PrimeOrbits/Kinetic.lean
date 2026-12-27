import Vendor.Whole.Dec27.PrimeOrbits.FirstOrbit
import Vendor.Whole.Dec25.SpectralWeight.TemporalGauge

/-!
# The orbits inside the 4D transfer kernel, and the one step where the picture stops

The tree's transfer kernel is `T = D · K · D`: `K = linkKernel β` turns the links (the time plaquettes), `D = e^{-β/2 · sliceAction}` weighs the spatial plaquettes (`transferKernel_apply`).

* `steps_eq`: the step on all the links is one integral over all of them.
* **`kinetic_eq`**: on gauge invariant functions `K` is `Λ` times the step on the links, `Λ = (e^{-β} Z_β)^{3L³}`. So the orbits of `FirstOrbit.lean` are the exact spectrum of `K`: **`kinetic_first`**, the empty slice at `Λ`, the plaquette at `Λ e^{-orbitMass}`, nothing in between.
* **`excited_le`**: with the spatial plaquettes in, every state above the vacuum still has eigenvalue at most `Λ e^{-orbitMass}`. The spatial plaquettes cannot lift an excited state.
* **`mass_ge`**: so `log (λ₀/λ₁) ≥ orbitMass β - log (Λ/λ₀)`. What is left is one number, `log (Λ/λ₀)`: how far the spatial plaquettes push the vacuum itself down. That number grows with the volume, and this is the step where counting orbits one at a time stops.

What was there: ym_gap's `LetterFlip.letter_through_potential`, the bound on the second eigenvalue of `D K D` for abstract operators, with the remark that the first is controlled only by an extensive quantity, and `KineticSlice.kineticContraction`, one factor of the Doeblin letter. Here it is the tree's kernel, with the four factors of the sharp letter that Gauss's law gives, and a statement about pairs of eigenfunctions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PrimeOrbits

open MeasureTheory Function RH.PatchGap StatementsV3 YMCentre.Toy2D RH.OneLinkSphere RH.TransferOperator

section steps

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {I : Type*} [Fintype I] [DecidableEq I]

theorem steps_list (w : C(G, ℝ)) (f : C(I → G, ℝ)) : ∀ (l : List I), l.Nodup → ∀ z, steps ν w l f z = ∫ y, (∏ i ∈ l.toFinset, w (y i)) * f (fun i => if i ∈ l then y i * z i else z i) ∂pr ν I
  | [], _, z => by simp [steps]
  | i :: l, hl, z => by
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    have hc : Continuous fun p : (I → G) × G => w p.2 * ((∏ j ∈ l.toFinset, w (p.1 j)) * f (fun j => if j ∈ l then p.1 j * update z i (p.2 * z i) j else update z i (p.2 * z i) j)) := by
      have h1 : ∀ j, Continuous fun p : (I → G) × G => update z i (p.2 * z i) j := fun j => (continuous_apply j).comp ((cu i z).comp (continuous_snd.mul continuous_const))
      refine (w.continuous.comp continuous_snd).mul ((continuous_finsetProd _ fun j _ => w.continuous.comp ((continuous_apply j).comp continuous_fst)).mul (f.continuous.comp (continuous_pi fun j => ?_)))
      by_cases h : j ∈ l
      · simp only [h, if_true]; exact ((continuous_apply j).comp continuous_fst).mul (h1 j)
      · simp only [h, if_false]; exact h1 j
    have hF : Continuous fun y : I → G => (∏ j ∈ (i :: l).toFinset, w (y j)) * f (fun j => if j ∈ i :: l then y j * z j else z j) := by
      refine (continuous_finsetProd _ fun j _ => w.continuous.comp (continuous_apply j)).mul (f.continuous.comp (continuous_pi fun j => ?_))
      by_cases h : j ∈ i :: l
      · simp only [h, if_true]; exact (continuous_apply j).mul continuous_const
      · simp only [h, if_false]; exact continuous_const
    have e : ∀ (y : I → G) (g : G), (∏ j ∈ (i :: l).toFinset, w (update y i g j)) * f (fun j => if j ∈ i :: l then update y i g j * z j else z j) =
        w g * ((∏ j ∈ l.toFinset, w (y j)) * f (fun j => if j ∈ l then y j * update z i (g * z i) j else update z i (g * z i) j)) := fun y g => by
      have e1 : ∏ j ∈ (i :: l).toFinset, w (update y i g j) = w g * ∏ j ∈ l.toFinset, w (y j) := by
        rw [List.toFinset_cons, Finset.prod_insert (fun h => hi (List.mem_toFinset.1 h)), update_self]
        congr 1
        exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (by rintro rfl; exact hi (List.mem_toFinset.1 hj))]
      have e2 : (fun j => if j ∈ i :: l then update y i g j * z j else z j) = fun j => if j ∈ l then y j * update z i (g * z i) j else update z i (g * z i) j := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj]
      rw [e1, e2, mul_assoc]
    rw [YMIRBasin.ConcreteLink.integral_pi_update (fun _ : I => ν) _ (int_c ν hF) i]
    simp only [e]
    rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    show ∫ g, w g * steps ν w l f (update z i (g * z i)) ∂ν = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only
    rw [integral_const_mul, steps_list w f l hl']

/-- **The step on all the links as one integral.** -/
theorem steps_eq (w : C(G, ℝ)) (f : C(I → G, ℝ)) (z : I → G) : steps ν w Finset.univ.toList f z = ∫ v, (∏ i, w (v i * (z i)⁻¹)) * f v ∂pr ν I := by
  rw [steps_list w f _ (Finset.nodup_toList _)]
  simp only [Finset.mem_toList, Finset.mem_univ, if_true, Finset.toList_toFinset]
  have hm : MeasurePreserving (fun v : I → G => fun i => v i * (z i)⁻¹) (pr ν I) (pr ν I) := measurePreserving_pi (fun _ => ν) (fun _ => ν) fun i => measurePreserving_mul_right ν (z i)⁻¹
  have hc : Continuous fun y : I → G => (∏ i, w (y i)) * f (fun i => y i * z i) :=
    (continuous_finsetProd _ fun j _ => w.continuous.comp (continuous_apply j)).mul (f.continuous.comp (continuous_pi fun j => (continuous_apply j).mul continuous_const))
  conv_lhs => rw [← hm.map_eq]
  rw [integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable]
  simp only [inv_mul_cancel_right]

end steps

/-! ### The kernel of the 4D lattice -/

variable {L : ℕ} [NeZero L]

/-- A function of the slice, on the flat links. -/
def flat (F : C(SliceConfig 2 L, ℝ)) : C(Lk L → SUN 2, ℝ) := ⟨fun z => F fun x i => z (x, i), F.continuous.comp (continuous_pi fun x => continuous_pi fun i => continuous_apply (x, i))⟩

theorem integral_flat (F : C(SliceConfig 2 L, ℝ)) : ∫ z, flat F z ∂pr (sunHaar 2) (Lk L) = ∫ U, F U ∂sliceHaar 2 L :=
  (measurePreserving_curry (ι := SliceSite L) (κ := Fin 3) (sunHaar 2)).integral_comp' (f := MeasurableEquiv.curry (SliceSite L) (Fin 3) (SUN 2)) fun U => F U

theorem gaugeInv_flat {F : C(SliceConfig 2 L, ℝ)} (hF : ∀ g U, F (sliceRotate g U) = F U) : GaugeInv (flat F) := fun g z => hF g fun x i => z (x, i)

/-- The kernel that turns the links. -/
def kin (β : ℝ) : C(SliceConfig 2 L × SliceConfig 2 L, ℝ) := ⟨fun p => linkKernel β p.1 p.2, continuous_linkKernel β⟩

/-- The eigenvalue of the empty slice. -/
def top (L : ℕ) [NeZero L] (β : ℝ) : ℝ := (Real.exp (-β) * Zβ β) ^ Fintype.card (Lk L)

theorem top_pos (β : ℝ) : 0 < top L β := pow_pos (mul_pos (Real.exp_pos _) (Zβ_pos β)) _

open RH.HurwitzGauge RH.SpectralWeight in
/-- **On gauge invariant functions the kernel of the time plaquettes is the step on the links.** -/
theorem kinetic_eq {β : ℝ} (hβ : 0 ≤ β) {F : C(SliceConfig 2 L, ℝ)} (hF : ∀ g U, F (sliceRotate g U) = F U) (U : SliceConfig 2 L) :
    act (sliceHaar 2 L) (kin β) F U = top L β * steps (sunHaar 2) (wt β) Finset.univ.toList (flat F) fun l => U l.1 l.2 := by
  let ω := wilson 2 hβ
  let T : C(SliceConfig 2 L × SliceConfig 2 L, ℝ) := ⟨timeOne ω, continuous_timeOne ω⟩
  have hT : ∀ U W V, timeW (L := L) ω U W V = Real.exp (-(β * timeAction U W V)) := fun U W V => by
    show ∏ x : SliceSite L, ∏ i : Fin 3, Real.exp (-(β * RH.TransferOperator.plaq 2 (timePlaquette U W V x i))) = _
    simp only [← Real.exp_sum]
    unfold timeAction
    simp only [Finset.mul_sum, Finset.sum_neg_distrib]
  have hK : ∀ U V, kin β (U, V) = ∫ W, T (U, sliceRotate W V) ∂gaugeHaar 2 L := fun U V => by
    show linkKernel β U V = _
    unfold linkKernel
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    show Real.exp (-(β * timeAction U W V)) = timeOne ω (U, sliceRotate W V)
    rw [← timeW_one, timeW_rotate_right, ← hT]; simp
  have h1 : act (sliceHaar 2 L) T F = act (sliceHaar 2 L) (kin β) F :=
    act_of_average (X := SliceConfig 2 L) (Y := SliceGauge 2 L) (sliceHaar 2 L) (gaugeHaar 2 L) (r := sliceRotate) continuous_rotate_swap measurePreserving_sliceRotate hK F hF
  rw [← h1, act_apply, steps_eq, ← integral_const_mul]
  let H : C(SliceConfig 2 L, ℝ) := ⟨fun V => T (U, V) * F V, (T.continuous.comp (Continuous.prodMk_right U)).mul F.continuous⟩
  have h2 := integral_flat H
  show ∫ V, H V ∂sliceHaar 2 L = _
  rw [← h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  show timeOne ω (U, fun x i => v (x, i)) * F (fun x i => v (x, i)) = top L β * ((∏ l : Lk L, wt β (v l * (U l.1 l.2)⁻¹)) * F (fun x i => v (x, i)))
  rw [← mul_assoc]
  congr 1
  have e : ∀ l : Lk L, ω.w (v l * (U l.1 l.2)⁻¹) = Real.exp (-β) * Zβ β * wt β (v l * (U l.1 l.2)⁻¹) := fun l => by
    show Real.exp (-(β * RH.TransferOperator.plaq 2 _)) = _
    rw [exp_neg_plaq_two, wt_apply]
    have := (Zβ_pos β).ne'
    field_simp
  show ∏ x : SliceSite L, ∏ i : Fin 3, ω.w (v (x, i) * (U x i)⁻¹) = _
  rw [← Fintype.prod_prod_type (f := fun l : Lk L => ω.w (v l * (U l.1 l.2)⁻¹))]
  simp only [e]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]; rfl

/-- `∫ F²` on the slice. -/
theorem nrm_flat (F : C(SliceConfig 2 L, ℝ)) : nrm (sunHaar 2) (flat F) = ∫ U, F U ^ 2 ∂sliceHaar 2 L := by
  let H : C(SliceConfig 2 L, ℝ) := ⟨fun U => F U ^ 2, F.continuous.pow 2⟩
  exact integral_flat H

theorem act_kin_sq {β : ℝ} (hβ : 0 ≤ β) {F : C(SliceConfig 2 L, ℝ)} (hF : ∀ g U, F (sliceRotate g U) = F U) :
    ∫ U, act (sliceHaar 2 L) (kin β) F U ^ 2 ∂sliceHaar 2 L = top L β ^ 2 * nrm (sunHaar 2) (steps (sunHaar 2) (wt β) Finset.univ.toList (flat F)) := by
  rw [← nrm_flat]
  unfold nrm
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show act (sliceHaar 2 L) (kin β) F (fun x i => z (x, i)) ^ 2 = _
  rw [kinetic_eq hβ hF, mul_pow]

/-- **Nothing between the empty slice and the plaquette**, for the part of the step that turns the links. -/
theorem kinetic_first (hL : 4 ≤ L) {β : ℝ} (hβ : 0 < β) {F : C(SliceConfig 2 L, ℝ)} (hF : ∀ g U, F (sliceRotate g U) = F U) (h0 : ∫ U, F U ∂sliceHaar 2 L = 0) :
    ∫ U, act (sliceHaar 2 L) (kin β) F U ^ 2 ∂sliceHaar 2 L ≤ (top L β * Real.exp (-orbitMass β)) ^ 2 * ∫ U, F U ^ 2 ∂sliceHaar 2 L := by
  rw [act_kin_sq hβ.le hF, mul_pow, mul_assoc, ← nrm_flat]
  exact mul_le_mul_of_nonneg_left ((first_orbit hL hβ).2.1 (flat F) (gaugeInv_flat hF) (by rw [integral_flat, h0])) (sq_nonneg _)

/-! ### The spatial plaquettes -/

/-- The weight of the spatial plaquettes, half to each step. -/
def dC (L : ℕ) [NeZero L] (β : ℝ) : C(SliceConfig 2 L, ℝ) := ⟨fun U => Real.exp (-(β / 2 * sliceAction U)), Real.continuous_exp.comp (continuous_const.mul continuous_sliceAction).neg⟩

theorem dC_le_one {β : ℝ} (hβ : 0 ≤ β) (U : SliceConfig 2 L) : dC L β U ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (by linarith) (sliceAction_nonneg U)))

theorem dC_pos (β : ℝ) (U : SliceConfig 2 L) : 0 < dC L β U := Real.exp_pos _

theorem dC_rotate (β : ℝ) (g : SliceGauge 2 L) (U : SliceConfig 2 L) : dC L β (sliceRotate g U) = dC L β U := by
  show Real.exp _ = Real.exp _
  rw [sliceAction_rotate]

theorem act_transfer (β : ℝ) (F : C(SliceConfig 2 L, ℝ)) (U : SliceConfig 2 L) : act (sliceHaar 2 L) (transferKernel 2 L β) F U = dC L β U * act (sliceHaar 2 L) (kin β) (dC L β * F) U := by
  rw [act_apply, act_apply, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  show transferKernel 2 L β (U, V) * F V = dC L β U * (linkKernel β U V * (dC L β V * F V))
  rw [transferKernel_apply]
  show dC L β U * linkKernel β U V * dC L β V * F V = _
  ring

theorem icont {F : SliceConfig 2 L → ℝ} (hF : Continuous F) : Integrable F (sliceHaar 2 L) := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **The full step lifts one state at most**: off the one function `D`, it still contracts by the mass of the lightest orbit. -/
theorem transfer_ceiling (hL : 4 ≤ L) {β : ℝ} (hβ : 0 < β) {F : C(SliceConfig 2 L, ℝ)} (hF : ∀ g U, F (sliceRotate g U) = F U) (h0 : ∫ U, dC L β U * F U ∂sliceHaar 2 L = 0) :
    ∫ U, act (sliceHaar 2 L) (transferKernel 2 L β) F U ^ 2 ∂sliceHaar 2 L ≤ (top L β * Real.exp (-orbitMass β)) ^ 2 * ∫ U, F U ^ 2 ∂sliceHaar 2 L := by
  have hdF : ∀ g U, (dC L β * F) (sliceRotate g U) = (dC L β * F) U := fun g U => by rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, dC_rotate, hF]
  have hd : ∀ (U : SliceConfig 2 L) (t : ℝ), (dC L β U * t) ^ 2 ≤ t ^ 2 := fun U t => by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg t) (pow_le_one₀ (dC_pos β U).le (dC_le_one hβ.le U))
  calc ∫ U, act (sliceHaar 2 L) (transferKernel 2 L β) F U ^ 2 ∂sliceHaar 2 L ≤ ∫ U, act (sliceHaar 2 L) (kin β) (dC L β * F) U ^ 2 ∂sliceHaar 2 L := by
        refine integral_mono (icont ((ContinuousMap.continuous _).pow 2)) (icont ((ContinuousMap.continuous _).pow 2)) fun U => ?_
        simp only [act_transfer]; exact hd U _
    _ ≤ (top L β * Real.exp (-orbitMass β)) ^ 2 * ∫ U, (dC L β * F) U ^ 2 ∂sliceHaar 2 L := kinetic_first hL hβ hdF h0
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_mono (icont ((ContinuousMap.continuous _).pow 2)) (icont (F.continuous.pow 2)) fun U => hd U _) (sq_nonneg _)

theorem eigen_gauge {β κ : ℝ} (hκ : κ ≠ 0) {f : C(SliceConfig 2 L, ℝ)} (hf : act (sliceHaar 2 L) (transferKernel 2 L β) f = κ • f) (g : SliceGauge 2 L) (U : SliceConfig 2 L) : f (sliceRotate g U) = f U := by
  have h1 : ∀ V, f V = κ⁻¹ * act (sliceHaar 2 L) (transferKernel 2 L β) f V := fun V => by
    rw [hf, ContinuousMap.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hκ]
  rw [h1, h1 U, act_apply, act_apply]
  simp only [transferKernel_gauge_left]

/-- **Every state above the vacuum pays the lightest orbit.** `ω` an eigenfunction at `λ₀`, `f` one at `λ₁ ≤ λ₀`, orthogonal: then `λ₁ ≤ Λ e^{-orbitMass}`, with the spatial plaquettes in, in every volume. -/
theorem excited_le (hL : 4 ≤ L) {β : ℝ} (hβ : 0 < β) {l0 l1 : ℝ} (h1 : 0 < l1) (h10 : l1 ≤ l0) {ω f : C(SliceConfig 2 L, ℝ)} (hω : act (sliceHaar 2 L) (transferKernel 2 L β) ω = l0 • ω) (hf : act (sliceHaar 2 L) (transferKernel 2 L β) f = l1 • f)
    (ho : ∫ U, ω U * f U ∂sliceHaar 2 L = 0) (nω : 0 < ∫ U, ω U ^ 2 ∂sliceHaar 2 L) (nf : 0 < ∫ U, f U ^ 2 ∂sliceHaar 2 L) : l1 ≤ top L β * Real.exp (-orbitMass β) := by
  have gω := eigen_gauge (h1.trans_le h10).ne' hω
  have gf := eigen_gauge h1.ne' hf
  have hM : 0 ≤ top L β * Real.exp (-orbitMass β) := mul_nonneg (top_pos β).le (Real.exp_pos _).le
  obtain ⟨a, b, hab, hd⟩ : ∃ a b : ℝ, 0 < a ^ 2 * (∫ U, ω U ^ 2 ∂sliceHaar 2 L) + b ^ 2 * ∫ U, f U ^ 2 ∂sliceHaar 2 L ∧ a * (∫ U, dC L β U * ω U ∂sliceHaar 2 L) + b * ∫ U, dC L β U * f U ∂sliceHaar 2 L = 0 := by
    by_cases h : ∫ U, dC L β U * f U ∂sliceHaar 2 L = 0
    · exact ⟨0, 1, by simpa using nf, by simp [h]⟩
    · exact ⟨∫ U, dC L β U * f U ∂sliceHaar 2 L, -∫ U, dC L β U * ω U ∂sliceHaar 2 L, by positivity, by ring⟩
  have quad : ∀ c d : ℝ, ∫ U, (c * ω U + d * f U) ^ 2 ∂sliceHaar 2 L = c ^ 2 * (∫ U, ω U ^ 2 ∂sliceHaar 2 L) + d ^ 2 * ∫ U, f U ^ 2 ∂sliceHaar 2 L := fun c d => by
    have e : ∀ U, (c * ω U + d * f U) ^ 2 = c ^ 2 * ω U ^ 2 + 2 * c * d * (ω U * f U) + d ^ 2 * f U ^ 2 := fun U => by ring
    have i1 : Integrable (fun U => c ^ 2 * ω U ^ 2) (sliceHaar 2 L) := (icont (ω.continuous.pow 2)).const_mul _
    have i2 : Integrable (fun U => 2 * c * d * (ω U * f U)) (sliceHaar 2 L) := (icont (ω.continuous.mul f.continuous)).const_mul _
    have i3 : Integrable (fun U => d ^ 2 * f U ^ 2) (sliceHaar 2 L) := (icont (f.continuous.pow 2)).const_mul _
    have i12 : Integrable (fun U => c ^ 2 * ω U ^ 2 + 2 * c * d * (ω U * f U)) (sliceHaar 2 L) := i1.add i2
    simp only [e]
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, ho]; ring
  set F : C(SliceConfig 2 L, ℝ) := a • ω + b • f with hF
  have hFa : ∀ U, F U = a * ω U + b * f U := fun U => rfl
  have hTF : ∀ U, act (sliceHaar 2 L) (transferKernel 2 L β) F U = a * l0 * ω U + b * l1 * f U := fun U => by
    have e1 := congrArg (fun h : C(SliceConfig 2 L, ℝ) => h U) hω
    have e2 := congrArg (fun h : C(SliceConfig 2 L, ℝ) => h U) hf
    simp only [act_apply, ContinuousMap.smul_apply, smul_eq_mul] at e1 e2
    rw [act_apply]
    have e : ∀ V, transferKernel 2 L β (U, V) * F V = a * (transferKernel 2 L β (U, V) * ω V) + b * (transferKernel 2 L β (U, V) * f V) := fun V => by rw [hFa]; ring
    have cT : Continuous fun V => transferKernel 2 L β (U, V) := (transferKernel 2 L β).continuous.comp (Continuous.prodMk_right U)
    have i1 : Integrable (fun V => a * (transferKernel 2 L β (U, V) * ω V)) (sliceHaar 2 L) := (icont (cT.mul ω.continuous)).const_mul _
    have i2 : Integrable (fun V => b * (transferKernel 2 L β (U, V) * f V)) (sliceHaar 2 L) := (icont (cT.mul f.continuous)).const_mul _
    simp only [e]
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, e1, e2]; ring
  have h0 : ∫ U, dC L β U * F U ∂sliceHaar 2 L = 0 := by
    have e : ∀ U, dC L β U * F U = a * (dC L β U * ω U) + b * (dC L β U * f U) := fun U => by rw [hFa]; ring
    have i1 : Integrable (fun U => a * (dC L β U * ω U)) (sliceHaar 2 L) := (icont ((dC L β).continuous.mul ω.continuous)).const_mul _
    have i2 : Integrable (fun U => b * (dC L β U * f U)) (sliceHaar 2 L) := (icont ((dC L β).continuous.mul f.continuous)).const_mul _
    simp only [e]
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, hd]
  have key := transfer_ceiling hL hβ (F := F) (fun g U => by rw [hFa, hFa, gω, gf]) h0
  simp only [hTF, hFa] at key
  rw [quad, quad] at key
  have h3 : l1 ^ 2 * (a ^ 2 * (∫ U, ω U ^ 2 ∂sliceHaar 2 L) + b ^ 2 * ∫ U, f U ^ 2 ∂sliceHaar 2 L) ≤ (a * l0) ^ 2 * (∫ U, ω U ^ 2 ∂sliceHaar 2 L) + (b * l1) ^ 2 * ∫ U, f U ^ 2 ∂sliceHaar 2 L := by
    have h4 : l1 ^ 2 ≤ l0 ^ 2 := pow_le_pow_left₀ h1.le h10 2
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_nonneg (sq_nonneg a) nω.le)
    nlinarith
  exact (pow_le_pow_iff_left₀ h1.le hM two_ne_zero).1 (le_of_mul_le_mul_right (h3.trans key) hab)

/-- **Where the count of single orbits stops.** The gap of the full step is at least the mass of the lightest orbit less `log (Λ/λ₀)`, what the spatial plaquettes take from the vacuum itself. -/
theorem mass_ge (hL : 4 ≤ L) {β : ℝ} (hβ : 0 < β) {l0 l1 : ℝ} (h1 : 0 < l1) (h10 : l1 ≤ l0) {ω f : C(SliceConfig 2 L, ℝ)} (hω : act (sliceHaar 2 L) (transferKernel 2 L β) ω = l0 • ω) (hf : act (sliceHaar 2 L) (transferKernel 2 L β) f = l1 • f)
    (ho : ∫ U, ω U * f U ∂sliceHaar 2 L = 0) (nω : 0 < ∫ U, ω U ^ 2 ∂sliceHaar 2 L) (nf : 0 < ∫ U, f U ^ 2 ∂sliceHaar 2 L) : orbitMass β - Real.log (top L β / l0) ≤ Real.log (l0 / l1) := by
  have h0 := h1.trans_le h10
  have h := Real.log_le_log h1 (excited_le hL hβ h1 h10 hω hf ho nω nf)
  rw [Real.log_mul (top_pos β).ne' (Real.exp_pos _).ne', Real.log_exp] at h
  rw [Real.log_div (top_pos β).ne' h0.ne', Real.log_div h0.ne' h1.ne']
  linarith

/-- The spatial plaquettes never lift the vacuum: `λ₀ ≤ Λ`, so `log (Λ/λ₀) ≥ 0`. -/
theorem vacuum_le {β : ℝ} (hβ : 0 < β) {l0 : ℝ} (h0 : 0 < l0) {ω : C(SliceConfig 2 L, ℝ)} (hω : act (sliceHaar 2 L) (transferKernel 2 L β) ω = l0 • ω) (nω : 0 < ∫ U, ω U ^ 2 ∂sliceHaar 2 L) : l0 ≤ top L β := by
  have gω := eigen_gauge h0.ne' hω
  have hdF : ∀ g U, (dC L β * ω) (sliceRotate g U) = (dC L β * ω) U := fun g U => by rw [ContinuousMap.mul_apply, ContinuousMap.mul_apply, dC_rotate, gω]
  have hd : ∀ (U : SliceConfig 2 L) (t : ℝ), (dC L β U * t) ^ 2 ≤ t ^ 2 := fun U t => by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg t) (pow_le_one₀ (dC_pos β U).le (dC_le_one hβ.le U))
  have hs : nrm (sunHaar 2) (steps (sunHaar 2) (wt β) Finset.univ.toList (flat (dC L β * ω))) ≤ nrm (sunHaar 2) (flat (dC L β * ω)) := by
    have := count_links (integral_wt β) (cHat_pos hβ 1).le (RH.TwoDTransfer.cHat_one_lt_one hβ).le (one_su2 hβ) (fun _ : C(Lk L → SUN 2, ℝ) => True) (fun _ _ _ => trivial) (fun _ _ _ => trivial) 0 (fun T hT => absurd hT (Nat.not_lt_zero _)) (flat (dC L β * ω)) trivial
    simpa using this
  have h1 : l0 ^ 2 * ∫ U, ω U ^ 2 ∂sliceHaar 2 L ≤ top L β ^ 2 * ∫ U, ω U ^ 2 ∂sliceHaar 2 L := by
    calc l0 ^ 2 * ∫ U, ω U ^ 2 ∂sliceHaar 2 L = ∫ U, act (sliceHaar 2 L) (transferKernel 2 L β) ω U ^ 2 ∂sliceHaar 2 L := by
          rw [← integral_const_mul, hω]
          refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          show l0 ^ 2 * ω U ^ 2 = (l0 * ω U) ^ 2
          ring
      _ ≤ ∫ U, act (sliceHaar 2 L) (kin β) (dC L β * ω) U ^ 2 ∂sliceHaar 2 L := by
          refine integral_mono (icont ((ContinuousMap.continuous _).pow 2)) (icont ((ContinuousMap.continuous _).pow 2)) fun U => ?_
          simp only [act_transfer]; exact hd U _
      _ ≤ top L β ^ 2 * nrm (sunHaar 2) (flat (dC L β * ω)) := by rw [act_kin_sq hβ.le hdF]; exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ ≤ _ := by
          rw [nrm_flat]
          exact mul_le_mul_of_nonneg_left (integral_mono (icont ((ContinuousMap.continuous _).pow 2)) (icont (ω.continuous.pow 2)) fun U => hd U _) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ h0.le (top_pos β).le two_ne_zero).1 (le_of_mul_le_mul_right h1 nω)

end RH.PrimeOrbits

end
