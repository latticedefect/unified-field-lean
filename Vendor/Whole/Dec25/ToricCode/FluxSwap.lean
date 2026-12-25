import Vendor.Whole.Dec24.CentreFlux.FluxDuality
import Vendor.Whole.Dec23.OneBox.FluxThree

/-!
# The two sides of the twist plane of a box may be exchanged

`RH.OneBox.fluxZ N hz hz2 β t a b c` is the weight of the states with odd flux on the box `t × a × b × c`, read along the period
`t` with the slice `a × b × c`. The twist lies in the plane of `t` and `a`. For every `N`, every central `z` with `z² = 1`, every
`β` and all sides with `t, a ≥ 1`:

* **`tw_swap`**: the twisted trace of the box is unchanged when `t` and `a` are exchanged. **`fluxZ_swap`**,
  **`noFluxZ_swap`**: so are the weights of the two flux sectors. `boxZ_swap`: the partition function itself (the field `swap₁`
  of `RH.OneBox.box_boxZ`, here at every `β`).
* `tw_swap₂`, `tw_swap₃`: the same for the other two time planes of `RH.OneBox.boxTwist3`: the twist through the second side of
  the slice exchanges `t` and `b`, the one through the third exchanges `t` and `c`.

How it goes. `sigZ sh s β` is the partition function `RH.OneBox.siteZ` with the face at `x` in the directions `μ, ν` multiplied
by `s x μ ν`. If the factors are central, square to one and do not see the order of the two directions (`FaceSign`), it is
unchanged by a relabelling of the sites and an exchange of the directions (`sigZ_congr`).

* **`tw_eq_sigZ`**: on any slice `S` with any central twist `c` of its links, the twisted trace of the transfer kernel is `sigZ`
  with the factors `c` on the time faces of one time step.
* **`tw_eq_seamAt`**: on a box these factors are `z` on the faces of the plane `(0, 1)` over one place `(t₀, a₀)` of that plane,
  and the place may be any. The exchange of the first two coordinates takes the place `(t₀, a₀)` to `(a₀, t₀)`.

On which theorems of the tree: the steps are those of `siteZ_congr`, `act4_cut`, `siteZ_time` (`BoxTorus.lean`) and of
`seamZ_eq`, `tw_box_eq` (`FluxDuality.lean`, the cube for `SU(2)`), done on any slice; by name `planes_perm`,
`measurePreserving_cutLinks`, `sAct_twist`, `twisted_eq_iter`, `Twist.sec_eq`, `boxZ_eq_trZ`, `siteZ_congr`.

Test for triviality: `sigZ_congr` is a change of variables. `tw_swap` is not one on the slices: `t` is the number of factors of
the transfer kernel on one side and a side of the slice on the other. It is the symmetry of the lattice under an exchange of two
axes and says nothing on the size of the flux weight.

Why it is here: `fluxZ` is a sum of powers in the period, so doubling the period at most squares it. With the exchange the same
holds in the first side of the slice, and doubling both sides of the twist plane at most raises it to the fourth power.
-/

set_option autoImplicit false

noncomputable section

namespace RH.ToricCode

open MeasureTheory StatementsV3 Filter RH.TransferOperator RH.OneBox RH.CentreFlux

/-! ## The partition function with central factors on the faces -/

section sites

variable {N : ℕ} {X : Type} (sh : Fin 4 → X → X) (s : X → Fin 4 → Fin 4 → SUN N)

/-- Factors on the faces that are central, square to one and do not see the order of the two directions. -/
structure FaceSign : Prop where
  symm : ∀ x μ ν, s x ν μ = s x μ ν
  central : ∀ x μ ν g, s x μ ν * g = g * s x μ ν
  sq : ∀ x μ ν, s x μ ν * s x μ ν = 1

variable {s} in
theorem plaq_sign_swap (hs : FaceSign s) (U : X → Fin 4 → SUN N) (x : X) (μ ν : Fin 4) :
    plaq N (s x μ ν * plaq4 sh U x μ ν) = plaq N (s x ν μ * plaq4 sh U x ν μ) := by
  rw [← plaq_inv N (s x μ ν * plaq4 sh U x μ ν), mul_inv_rev, inv_eq_of_mul_eq_one_right (hs.sq x μ ν),
    ← hs.central, hs.symm x μ ν]
  congr 2
  unfold plaq4
  group

variable [Fintype X]

/-- The action density with the factors `s` on the faces. -/
def sigAct (U : X → Fin 4 → SUN N) : ℝ :=
  ∑ x : X, ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), plaq N (s x μ ν * plaq4 sh U x μ ν)

/-- The partition function on the sites `X` with the factors `s` on the faces. -/
def sigZ (β : ℝ) : ℝ :=
  ∫ U : X → Fin 4 → SUN N, Real.exp (-(β * sigAct sh s U)) ∂Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N

/-- With no factors it is the partition function. -/
theorem sigZ_one (β : ℝ) : sigZ sh (fun _ _ _ => (1 : SUN N)) β = siteZ N sh β := by
  unfold sigZ siteZ sigAct act4
  simp only [one_mul]

variable {s} in
/-- **Relabelling the sites and exchanging the directions, with factors on the faces.** -/
theorem sigZ_congr {Y : Type} [Fintype Y] (shY : Fin 4 → Y → Y) {sY : Y → Fin 4 → Fin 4 → SUN N} (hY : FaceSign sY)
    (e : X ≃ Y) (σ : Equiv.Perm (Fin 4)) (h : ∀ μ x, e (sh μ x) = shY (σ μ) (e x))
    (hs : ∀ x μ ν, s x μ ν = sY (e x) (σ μ) (σ ν)) (β : ℝ) : sigZ sh s β = sigZ shY sY β := by
  have m1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN N) e).symm
      (Measure.pi fun _ : Y => Measure.pi fun _ : Fin 4 => sunHaar N)
      (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) :=
    (measurePreserving_piCongrLeft (fun _ : Y => Measure.pi fun _ : Fin 4 => sunHaar N) e).symm _
  have m2 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : X => (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN N) σ).symm)
      (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N)
      (Measure.pi fun _ : X => Measure.pi fun _ : Fin 4 => sunHaar N) :=
    measurePreserving_pi _ _ fun _ => (measurePreserving_piCongrLeft (fun _ : Fin 4 => sunHaar N) σ).symm _
  have m := m2.comp m1
  unfold sigZ
  rw [← m.integral_comp' (f := (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN N) e).symm.trans
    (MeasurableEquiv.piCongrRight fun _ : X => (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN N) σ).symm))]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show Real.exp (-(β * sigAct sh s fun x μ => V (e x) (σ μ))) = Real.exp (-(β * sigAct shY sY V))
  congr 3
  unfold sigAct
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← planes_perm (fun μ ν => plaq N (sY (e x) μ ν * plaq4 shY V (e x) μ ν))
    (fun μ ν => plaq_sign_swap shY hY V (e x) μ ν) σ]
  refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  simp only [plaq4, h, hs]

end sites

/-! ## The twisted trace of any slice -/

section time

variable {N n : ℕ} {S : Type} {sh : Fin 3 → S → S} {c : S → Fin 3 → SUN N}

/-- The factors `c` of the links of a slice, on the time faces of the step into the time `0`. -/
def timeSign (n : ℕ) (c : S → Fin 3 → SUN N) (x : ZMod n × S) (μ ν : Fin 4) : SUN N :=
  if x.1 + 1 = 0 then
    Fin.cases (motive := fun _ => SUN N) (Fin.cases (motive := fun _ => SUN N) 1 (c x.2) ν)
      (fun i => Fin.cases (motive := fun _ => SUN N) (c x.2 i) (fun _ => 1) ν) μ
  else 1

theorem timeSign_zero_succ (x : ZMod n × S) (i : Fin 3) :
    timeSign n c x 0 i.succ = if x.1 + 1 = 0 then c x.2 i else 1 := rfl

theorem timeSign_succ_succ (x : ZMod n × S) (i j : Fin 3) : timeSign n c x i.succ j.succ = 1 := by
  unfold timeSign
  split_ifs <;> rfl

theorem faceSign_timeSign (hc : CentreTwist sh c) : FaceSign (timeSign n c) where
  symm x μ ν := by
    unfold timeSign
    split_ifs
    · refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν <;> rfl
    · rfl
  central x μ ν g := by
    have h1 : (1 : SUN N) * g = g * 1 := by rw [one_mul, mul_one]
    unfold timeSign
    split_ifs
    · refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν <;>
        first | exact h1 | exact hc.central _ _ g
    · exact h1
  sq x μ ν := by
    have h1 : (1 : SUN N) * 1 = 1 := one_mul 1
    unfold timeSign
    split_ifs
    · refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν <;>
        first | exact h1 | exact hc.sq _ _
    · exact h1

/-- The slice after the step `t`, twisted when the step runs into the time `0`. -/
def seamStep (c : S → Fin 3 → SUN N) (t : ZMod n) (V : Links N S) : Links N S := if t + 1 = 0 then twistLinks c V else V

theorem tPlaq_seamStep (hc : CentreTwist sh c) (t : ZMod n) (U : Links N S) (W : Rungs N S) (V : Links N S) (x : S)
    (i : Fin 3) : timeSign n c (t, x) 0 i.succ * tPlaq sh U W V x i = tPlaq sh U W (seamStep c t V) x i := by
  rw [timeSign_zero_succ]
  unfold seamStep
  split_ifs
  · show c x i * (W x * V x i * (W (sh i x))⁻¹ * (U x i)⁻¹) = W x * (c x i * V x i) * (W (sh i x))⁻¹ * (U x i)⁻¹
    rw [← mul_assoc (W x), ← hc.central x i (W x)]
    simp only [mul_assoc]
  · rw [one_mul]

variable [Fintype S]

theorem continuous_seamStep (t : ZMod n) : Continuous (seamStep c t) := by
  unfold seamStep
  split_ifs
  · exact continuous_twistLinks
  · exact continuous_id

theorem sAct_seamStep (hc : CentreTwist sh c) (t : ZMod n) (V : Links N S) : sAct sh (seamStep c t V) = sAct sh V := by
  unfold seamStep
  split_ifs
  · exact sAct_twist hc V
  · rfl

variable [NeZero n]

/-- **The action with a twisted time step, in slices.** -/
theorem sigAct_cut (hc : CentreTwist sh c) (U : ZMod n × S → Fin 4 → SUN N) :
    sigAct (timeSh n sh) (timeSign n c) U =
      ∑ t : ZMod n, (sAct sh ((cut N n S U).2 t) +
        tAct sh ((cut N n S U).2 t) ((cut N n S U).1 t) (seamStep c t ((cut N n S U).2 (t + 1)))) := by
  unfold sigAct
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold sAct tAct
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_succ (n := 3), add_comm]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ (n := 3)]
    simp only [Fin.not_lt_zero, if_false, zero_add, Fin.succ_lt_succ_iff, timeSign_succ_succ, one_mul]
    exact Finset.sum_congr rfl fun j _ => rfl
  · rw [Finset.sum_filter, Fin.sum_univ_succ (n := 3)]
    simp only [lt_irrefl, if_false, zero_add, Fin.succ_pos, if_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← tPlaq_seamStep hc]
    rfl

/-- **With a twisted time step the partition function is the cyclic integral of the transfer kernel with that step twisted.** -/
theorem sigZ_time (hc : CentreTwist sh c) (β : ℝ) :
    sigZ (timeSh n sh) (timeSign n c) β = ∫ u, ∏ t : ZMod n, siteKernel N sh β (u t, seamStep c t (u (t + 1)))
      ∂(Measure.pi fun _ : ZMod n => linkHaar N S) := by
  let F : (ZMod n → Rungs N S) × (ZMod n → Links N S) → ℝ := fun p =>
    Real.exp (-(β * ∑ t : ZMod n, (sAct sh (p.2 t) + tAct sh (p.2 t) (p.1 t) (seamStep c t (p.2 (t + 1))))))
  have h1 : sigZ (timeSh n sh) (timeSign n c) β =
      ∫ p, F p ∂((Measure.pi fun _ : ZMod n => rungHaar N S).prod (Measure.pi fun _ : ZMod n => linkHaar N S)) := by
    rw [← (measurePreserving_cutLinks (N := N) (n := n) (S := S)).integral_comp' (f := cut N n S)]
    unfold sigZ
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [F, sigAct_cut hc]
  have hF0 : Continuous F := by
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun t _ => ?_)).neg
    refine ((continuous_sAct sh).comp (by fun_prop)).add ?_
    exact (continuous_tAct sh).comp
      (f := fun p : (ZMod n → Rungs N S) × (ZMod n → Links N S) => ((p.2 t, seamStep c t (p.2 (t + 1))), p.1 t))
      (((continuous_apply t).comp continuous_snd).prodMk
        ((continuous_seamStep t).comp ((continuous_apply (t + 1)).comp continuous_snd)) |>.prodMk
          ((continuous_apply t).comp continuous_fst))
  rw [h1, integral_prod_symm _ (hF0.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show ∫ W, F (W, U) ∂(Measure.pi fun _ : ZMod n => rungHaar N S) =
    ∏ t, siteKernel N sh β (U t, seamStep c t (U (t + 1)))
  have hF : ∀ W : ZMod n → Rungs N S, F (W, U) =
      (∏ t, Real.exp (-(β * sAct sh (U t)))) *
        ∏ t, Real.exp (-(β * tAct sh (U t) (W t) (seamStep c t (U (t + 1))))) := fun W => by
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    refine congrArg Real.exp ?_
    show -(β * ∑ t : ZMod n, (sAct sh (U t) + tAct sh (U t) (W t) (seamStep c t (U (t + 1))))) = _
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  simp only [hF]
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (f := fun t (W : Rungs N S) => Real.exp (-(β * tAct sh (U t) W (seamStep c t (U (t + 1))))))]
  have hsq : ∏ t, Real.exp (-(β * sAct sh (U t))) =
      (∏ t, Real.exp (-(β / 2 * sAct sh (U t)))) * ∏ t, Real.exp (-(β / 2 * sAct sh (U (t + 1)))) := by
    have hr : ∏ t, Real.exp (-(β / 2 * sAct sh (U (t + 1)))) = ∏ t, Real.exp (-(β / 2 * sAct sh (U t))) :=
      Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) fun t => Real.exp (-(β / 2 * sAct sh (U t)))
    rw [hr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [siteKernel_apply, sAct_seamStep hc]
  unfold stepKernel
  ring

omit [NeZero n] in
/-- **The twisted trace of the transfer kernel of any slice is the partition function with one twisted time step.** -/
theorem tw_eq_sigZ (hc : CentreTwist sh c) (β : ℝ) (m : ℕ) :
    (kernelTwist hc β).tw (m + 1) = sigZ (timeSh (m + 1) sh) (timeSign (m + 1) c) β := by
  rw [sigZ_time hc, Twist.tw, Nat.add_sub_cancel]
  exact (twisted_eq_iter (linkHaar N S) (siteKernel N sh β) (continuous_twistLinks (c := c)) m).symm

end time

/-! ## Boxes -/

section box

variable {N : ℕ} {z : SUN N}

/-- `z` on the faces of the plane `(0, 1)` over the place `(t₀, a₀)` of that plane, in either order of the directions. -/
def seamAt (z : SUN N) {t a : ℕ} {R : Type} (t₀ : ZMod (t + 1)) (a₀ : Fin (a + 1)) (x : ZMod (t + 1) × Fin (a + 1) × R)
    (μ ν : Fin 4) : SUN N :=
  if ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) ∧ x.1 = t₀ ∧ x.2.1 = a₀ then z else 1

theorem faceSign_seamAt (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) {t a : ℕ} {R : Type} (t₀ : ZMod (t + 1))
    (a₀ : Fin (a + 1)) : FaceSign (seamAt (R := R) z t₀ a₀) where
  symm x μ ν := by
    unfold seamAt
    exact if_congr (and_congr_left' ⟨fun h => h.symm.imp And.symm And.symm, fun h => h.symm.imp And.symm And.symm⟩) rfl rfl
  central x μ ν g := by unfold seamAt; split_ifs <;> simp [hz]
  sq x μ ν := by unfold seamAt; split_ifs <;> simp [hz2]

/-- **The twisted trace of a box is the partition function with a seam, at any place of the twist plane.** -/
theorem tw_eq_seamAt (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ) (t a b c : ℕ) (t₀ : ZMod (t + 1))
    (a₀ : Fin (a + 1)) :
    (boxTwist N hz hz2 β (a + 1) b c).tw (t + 1) = sigZ (timeSh (t + 1) (sliceSh (a + 1) b c)) (seamAt z t₀ a₀) β := by
  refine (tw_eq_sigZ (centreTwist_flip hz hz2 (a + 1) b c) β t).trans ?_
  refine sigZ_congr _ _ (faceSign_seamAt hz hz2 t₀ a₀)
    ((Equiv.addRight (t₀ + 1)).prodCongr ((Equiv.addRight a₀).prodCongr (Equiv.refl _))) (Equiv.refl _)
    (fun μ x => ?_) (fun x μ ν => ?_) β
  · refine Fin.cases ?_ (fun i => ?_) μ
    · exact Prod.ext (add_right_comm x.1 1 (t₀ + 1)) rfl
    · fin_cases i
      · refine Prod.ext rfl (Prod.ext ?_ rfl)
        show finRotate (a + 1) x.2.1 + a₀ = finRotate (a + 1) (x.2.1 + a₀)
        rw [finRotate_apply, finRotate_apply, add_right_comm]
      · rfl
      · rfl
  · have h1 : x.1 + (t₀ + 1) = t₀ ↔ x.1 + 1 = 0 := by
      rw [show x.1 + (t₀ + 1) = (x.1 + 1) + t₀ by ring, add_eq_right]
    have h2 : x.2.1 + a₀ = a₀ ↔ (x.2.1 : ℕ) = 0 := by rw [add_eq_right, Fin.ext_iff]; rfl
    show timeSign (t + 1) (RH.OneBox.flip z (a + 1) b c) x μ ν =
      if ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) ∧ x.1 + (t₀ + 1) = t₀ ∧ x.2.1 + a₀ = a₀ then z else 1
    simp only [h1, h2]
    refine Fin.cases ?_ (fun i => ?_) μ <;> refine Fin.cases ?_ (fun j => ?_) ν
    · simp [timeSign]
    · rw [timeSign_zero_succ]
      by_cases h : x.1 + 1 = 0 <;> fin_cases j <;> simp [h, RH.OneBox.flip]
    · rw [(faceSign_timeSign (centreTwist_flip hz hz2 (a + 1) b c)).symm, timeSign_zero_succ]
      by_cases h : x.1 + 1 = 0 <;> fin_cases i <;> simp [h, RH.OneBox.flip]
    · rw [timeSign_succ_succ]
      simp

theorem tw_swap_succ (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ) (t a b c : ℕ) :
    (boxTwist N hz hz2 β (a + 1) b c).tw (t + 1) = (boxTwist N hz hz2 β (t + 1) b c).tw (a + 1) := by
  rw [tw_eq_seamAt hz hz2 β t a b c 0 0, tw_eq_seamAt hz hz2 β a t b c 0 0]
  refine sigZ_congr _ _ (faceSign_seamAt hz hz2 _ _)
    (⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩ :
      ZMod (t + 1) × Fin (a + 1) × Fin b × Fin c ≃ ZMod (a + 1) × Fin (t + 1) × Fin b × Fin c)
    (Equiv.swap 0 1) (fun μ x => ?_) (fun x μ ν => ?_) β
  · fin_cases μ
    · exact Prod.ext rfl (Prod.ext (finRotate_apply (n := t + 1) x.1).symm rfl)
    · exact Prod.ext (finRotate_apply (n := a + 1) x.2.1) rfl
    · rfl
    · rfl
  · have e : (((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) ∧ x.1 = 0 ∧ x.2.1 = 0) ↔
        (((Equiv.swap (0 : Fin 4) 1 μ = 0 ∧ Equiv.swap (0 : Fin 4) 1 ν = 1) ∨
          (Equiv.swap (0 : Fin 4) 1 μ = 1 ∧ Equiv.swap (0 : Fin 4) 1 ν = 0)) ∧ x.2.1 = 0 ∧ x.1 = 0) := by
      rw [and_comm (a := x.1 = 0)]
      refine and_congr_left' ?_
      revert μ ν
      decide
    unfold seamAt
    exact if_congr e rfl rfl

/-- The twist through the second side of the slice is the twist through the first side of the slice with the two exchanged. -/
theorem tw_flipAt_one (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ) (t a b c : ℕ) :
    (boxTwist3 N hz hz2 β a b c).t₂.tw (t + 1) = (boxTwist N hz hz2 β b a c).tw (t + 1) := by
  refine (tw_eq_sigZ (centreTwist_flipAt hz hz2 a b c 1) β t).trans
    (Eq.trans ?_ (tw_eq_sigZ (centreTwist_flip hz hz2 b a c) β t).symm)
  refine sigZ_congr _ _ (faceSign_timeSign (centreTwist_flip hz hz2 b a c))
    ⟨fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2), fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2), fun _ => rfl, fun _ => rfl⟩
    (Equiv.swap 1 2) (fun μ x => ?_) (fun x μ ν => ?_) β
  · fin_cases μ <;> rfl
  · have h2 : ∀ k : Fin 3, flipAt z a b c 1 x.2 k =
        RH.OneBox.flip z b a c (x.2.2.1, x.2.1, x.2.2.2) (Equiv.swap (0 : Fin 3) 1 k) := fun k => by
      have h3 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
      fin_cases k <;> simp [flipAt, RH.OneBox.flip, coord, h3]
    unfold timeSign
    refine if_congr Iff.rfl ?_ rfl
    fin_cases μ <;> fin_cases ν <;> first | rfl | exact h2 0 | exact h2 1 | exact h2 2

/-- The twist through the third side of the slice is the twist through the first side of the slice with the two exchanged. -/
theorem tw_flipAt_two (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ) (t a b c : ℕ) :
    (boxTwist3 N hz hz2 β a b c).t₃.tw (t + 1) = (boxTwist N hz hz2 β c b a).tw (t + 1) := by
  refine (tw_eq_sigZ (centreTwist_flipAt hz hz2 a b c 2) β t).trans
    (Eq.trans ?_ (tw_eq_sigZ (centreTwist_flip hz hz2 c b a) β t).symm)
  refine sigZ_congr _ _ (faceSign_timeSign (centreTwist_flip hz hz2 c b a))
    ⟨fun p => (p.1, p.2.2.2, p.2.2.1, p.2.1), fun p => (p.1, p.2.2.2, p.2.2.1, p.2.1), fun _ => rfl, fun _ => rfl⟩
    (Equiv.swap 1 3) (fun μ x => ?_) (fun x μ ν => ?_) β
  · fin_cases μ <;> rfl
  · have h2 : ∀ k : Fin 3, flipAt z a b c 2 x.2 k =
        RH.OneBox.flip z c b a (x.2.2.2, x.2.2.1, x.2.1) (Equiv.swap (0 : Fin 3) 2 k) := fun k => by
      have h3 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
      fin_cases k <;> simp [flipAt, RH.OneBox.flip, coord, h3]
    unfold timeSign
    refine if_congr Iff.rfl ?_ rfl
    fin_cases μ <;> fin_cases ν <;> first | rfl | exact h2 0 | exact h2 1 | exact h2 2

variable (N) (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ) (t a b c : ℕ)

/-- **The two sides of the twist plane may be exchanged in the twisted trace.** -/
theorem tw_swap [NeZero t] [NeZero a] : (boxTwist N hz hz2 β a b c).tw t = (boxTwist N hz hz2 β t b c).tw a := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne t)
  obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne a)
  exact tw_swap_succ hz hz2 β t' a' b c

/-- The same for the twist through the second side of the slice. -/
theorem tw_swap₂ [NeZero t] [NeZero b] :
    (boxTwist3 N hz hz2 β a b c).t₂.tw t = (boxTwist3 N hz hz2 β a t c).t₂.tw b := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne t)
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne b)
  exact (tw_flipAt_one hz hz2 β t' a _ c).trans ((tw_swap_succ hz hz2 β t' b' a c).trans (tw_flipAt_one hz hz2 β b' a _ c).symm)

/-- The same for the twist through the third side of the slice. -/
theorem tw_swap₃ [NeZero t] [NeZero c] :
    (boxTwist3 N hz hz2 β a b c).t₃.tw t = (boxTwist3 N hz hz2 β a b t).t₃.tw c := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne t)
  obtain ⟨c', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne c)
  exact (tw_flipAt_two hz hz2 β t' a b _).trans ((tw_swap_succ hz hz2 β t' c' b a).trans (tw_flipAt_two hz hz2 β c' a b _).symm)

/-- The partition function of a box does not see the exchange of its first two sides, at every `β`. -/
theorem boxZ_swap : boxZ N β t a b c = boxZ N β a t b c := by
  refine siteZ_congr _ _ ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩
    (Equiv.swap 0 1) (fun μ x => ?_) β
  fin_cases μ <;> rfl

/-- **The two sides of the twist plane may be exchanged in the weight of the odd flux.** -/
theorem fluxZ_swap [NeZero t] [NeZero a] : fluxZ N hz hz2 β t a b c = fluxZ N hz hz2 β a t b c := by
  unfold fluxZ
  rw [Twist.sec_eq _ (by norm_num), Twist.sec_eq _ (by norm_num), ← boxZ_eq_trZ, ← boxZ_eq_trZ, tw_swap, boxZ_swap]

/-- **The two sides of the twist plane may be exchanged in the weight of the states with no flux.** -/
theorem noFluxZ_swap [NeZero t] [NeZero a] : noFluxZ N hz hz2 β t a b c = noFluxZ N hz hz2 β a t b c := by
  unfold noFluxZ
  rw [Twist.sec_eq _ (by norm_num), Twist.sec_eq _ (by norm_num), ← boxZ_eq_trZ, ← boxZ_eq_trZ, tw_swap, boxZ_swap]

end box

end RH.ToricCode
