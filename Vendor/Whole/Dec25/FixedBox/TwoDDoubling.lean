import Vendor.Whole.Dec24.TwoDTransfer.WilsonSlice
import Vendor.Whole.Dec25.FixedBox.FiniteMass
import Vendor.Whole.Dec25.MagneticPath.BondPath
import Vendor.Whole.Dec25.WeakCoupling.PullRatio
import Vendor.Whole.Dec25.WeakCoupling.SpaceDecimation

/-!
# Two dimensions: every doubling is exact, with factor one

`ker2 ω L`: the transfer kernel of the 2D theory on the slices of side `L`, for any plaquette weight `ω` on `SU(2)`.
* `time_step`: two time steps of `ω` are one step of `ω * ω`, on the same slices. `space_step`: on a slice of doubled side, `ω` is `ω * ω` on the
  joined slice.
* **`doubling2D_iff`**: so for `0 ≤ r < 1` the side `m` with the decimated weight `dec2 ω = (ω * ω) * (ω * ω)` has the ratio `r` **exactly when**
  the side `2m` with `ω` has the ratio `√r`. **`doubles2D`**: the 2D form of one doubling, with factor `1`, for every weight.
* **`chain2D_iff`**: `K` doublings: `e^{-δ}` at side `m` with `dec2^[K] ω` exactly when `e^{-δ/2^K}` at side `2^K m` with `ω`.
  `moveRate2D`: the whole flow, with `η = 0` and `κ = 1`.
* `wilson_chain`: the check against `sliceKer_hasRatio`: for Wilson's weight the hypothesis of the chain holds at every level.

**The step with no counterpart in four dimensions** is `space_step`: the middle link of a coarse bond lies on exactly two plaquettes, so integrating
it convolves two weights (`conv_glue`). In four dimensions a link lies on six plaquettes, and the integral over the middle link is no convolution of
two; bond moving is there to restore this step, and `MoveRateAt` compares the moved weight with the uniform one. In 2D there is no such comparison.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FixedBox

open MeasureTheory StatementsV3 Filter Topology RH.TransferOperator RH.HurwitzGauge RH.WeakCoupling YMCentre.Toy2D RH.TwoDTransfer

/-! ## Rows over an index type with a shift -/

section rows

variable {X : Type} [Fintype X] (ω : PlaqWeight 2) (sh : X → X)

/-- One row of plaquettes: `s` below, `s'` above, `u` the links in time. -/
def rowF (s s' u : X → SUN 2) : ℝ := ∏ x, ω.w (s x * u (sh x) * (s' x)⁻¹ * (u x)⁻¹)

/-- The kernel of one step. -/
def kerF (s s' : X → SUN 2) : ℝ := ∫ u, rowF ω sh s s' u ∂hM X

theorem cont_row {Z : Type*} [TopologicalSpace Z] {a b c : Z → X → SUN 2} (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous fun z => rowF ω sh (a z) (b z) (c z) := by
  unfold rowF
  refine continuous_finsetProd _ fun x _ => ω.cont.comp ?_
  fun_prop

theorem continuous_kerF : Continuous fun p : (X → SUN 2) × (X → SUN 2) => kerF ω sh p.1 p.2 := by
  have h := continuous_parametric_integral_of_continuous (μ := hM X) (s := Set.univ)
    (f := fun (p : (X → SUN 2) × (X → SUN 2)) (u : X → SUN 2) => rowF ω sh p.1 p.2 u)
    (cont_row ω sh (Z := ((X → SUN 2) × (X → SUN 2)) × (X → SUN 2)) (a := fun p => p.1.1) (b := fun p => p.1.2) (c := fun p => p.2)
      (by fun_prop) (by fun_prop) (by fun_prop)) isCompact_univ
  unfold kerF
  simpa only [Measure.restrict_univ] using h

theorem cont_ker {Z : Type*} [TopologicalSpace Z] {a b : Z → X → SUN 2} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun z => kerF ω sh (a z) (b z) :=
  Continuous.comp (g := fun p : (X → SUN 2) × (X → SUN 2) => kerF ω sh p.1 p.2) (f := fun z => (a z, b z)) (continuous_kerF ω sh) (ha.prodMk hb)

theorem rowF_pos (s s' u : X → SUN 2) : 0 < rowF ω sh s s' u := Finset.prod_pos fun _ _ => ω.w_pos _

theorem kerF_pos (s s' : X → SUN 2) : 0 < kerF ω sh s s' := by
  have hc : Continuous fun u => rowF ω sh s s' u := cont_row ω sh continuous_const continuous_const continuous_id
  unfold kerF
  exact integral_pos_of_integrable_nonneg_nonzero (x := fun _ => 1) hc (int_hM hc) (fun u => (rowF_pos ω sh s s' u).le) (rowF_pos ω sh s s' _).ne'

/-- Reflection in time. -/
theorem kerF_symm (s s' : X → SUN 2) : kerF ω sh s s' = kerF ω sh s' s := by
  unfold kerF
  rw [← integral_inv_eq_self (fun u => rowF ω sh s' s u)]
  refine integral_congr_ae (Eventually.of_forall fun u => Finset.prod_congr rfl fun x _ => ?_)
  show ω.w (s x * u (sh x) * (s' x)⁻¹ * (u x)⁻¹) = ω.w (s' x * (u (sh x))⁻¹ * (s x)⁻¹ * (u x)⁻¹⁻¹)
  rw [← ω.inv (s' x * _ * _ * _), show (s' x * (u (sh x))⁻¹ * (s x)⁻¹ * (u x)⁻¹⁻¹)⁻¹ = (u x)⁻¹ * (s x * u (sh x) * (s' x)⁻¹) by group, w_comm ω (u x)⁻¹]

theorem swapM {F : (X → SUN 2) × (X → SUN 2) → ℝ} (hF : Continuous F) :
    ∫ x, ∫ y, F (x, y) ∂hM X ∂hM X = ∫ y, ∫ x, F (x, y) ∂hM X ∂hM X :=
  integral_integral_swap (f := fun x y => F (x, y)) (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

/-- One link at a time: each integrated link lies on two plaquettes. -/
theorem prod_glue (a b : X → SUN 2) : ∫ c, ∏ x, (ω.w (a x * (c x)⁻¹) * ω.w (c x * b x)) ∂hM X = ∏ x, (convW ω).w (a x * b x) := by
  have h := integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : X => sunHaar 2) (fun (x : X) (c : SUN 2) => ω.w (a x * c⁻¹) * ω.w (c * b x))
  exact h.trans (Finset.prod_congr rfl fun x _ => conv_glue ω _ _)

theorem mid_step (s s' u v : X → SUN 2) : ∫ z, rowF ω sh s z u * rowF ω sh z s' v ∂hM X = rowF (convW ω) sh s s' (u * v) := by
  have e : ∀ z : X → SUN 2, rowF ω sh s z u * rowF ω sh z s' v =
      ∏ x, (ω.w (((u x)⁻¹ * s x * u (sh x)) * (z x)⁻¹) * ω.w (z x * (v (sh x) * (s' x)⁻¹ * (v x)⁻¹))) := fun z => by
    unfold rowF
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [w_comm ω (s x * u (sh x) * (z x)⁻¹) (u x)⁻¹]
    simp only [mul_assoc]
  simp only [e]
  rw [prod_glue ω (fun x => (u x)⁻¹ * s x * u (sh x)) fun x => v (sh x) * (s' x)⁻¹ * (v x)⁻¹]
  unfold rowF
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [show (u x)⁻¹ * s x * u (sh x) * (v (sh x) * (s' x)⁻¹ * (v x)⁻¹) =
    (u x)⁻¹ * (s x * u (sh x) * (v (sh x) * (s' x)⁻¹ * (v x)⁻¹)) by group, w_comm (convW ω)]
  simp only [Pi.mul_apply, mul_inv_rev, mul_assoc]

/-- **Two time steps of `ω` are one step of `ω * ω`.** -/
theorem time_step (s s' : X → SUN 2) : ∫ z, kerF ω sh s z * kerF ω sh z s' ∂hM X = kerF (convW ω) sh s s' := by
  have c1 : Continuous fun p : (X → SUN 2) × (X → SUN 2) => rowF ω sh s p.1 p.2 := cont_row ω sh continuous_const continuous_fst continuous_snd
  have c2 : Continuous fun p : (X → SUN 2) × (X → SUN 2) => rowF ω sh p.1 s' p.2 := cont_row ω sh continuous_fst continuous_const continuous_snd
  have ck : Continuous fun p : (X → SUN 2) × (X → SUN 2) => kerF ω sh p.1 s' := cont_ker ω sh continuous_fst continuous_const
  have c3 : ∀ u, Continuous fun p : (X → SUN 2) × (X → SUN 2) => rowF ω sh s p.1 u := fun u =>
    cont_row ω sh continuous_const continuous_fst continuous_const
  have s1 : ∫ z, kerF ω sh s z * kerF ω sh z s' ∂hM X = ∫ z, ∫ u, rowF ω sh s z u * kerF ω sh z s' ∂hM X ∂hM X :=
    integral_congr_ae (Eventually.of_forall fun z => (integral_mul_const _ _).symm)
  have s2 := swapM (F := fun p => rowF ω sh s p.1 p.2 * kerF ω sh p.1 s') (c1.mul ck)
  have s3 : ∀ u, ∫ z, rowF ω sh s z u * kerF ω sh z s' ∂hM X = kerF (convW ω) sh s s' := fun u => by
    have t1 : ∫ z, rowF ω sh s z u * kerF ω sh z s' ∂hM X = ∫ z, ∫ v, rowF ω sh s z u * rowF ω sh z s' v ∂hM X ∂hM X :=
      integral_congr_ae (Eventually.of_forall fun z => (integral_const_mul _ _).symm)
    have t2 := swapM (F := fun p => rowF ω sh s p.1 u * rowF ω sh p.1 s' p.2) ((c3 u).mul c2)
    rw [t1]
    refine t2.trans ?_
    simp only [mid_step]
    exact integral_mul_left_eq_self (μ := hM X) (fun v => rowF (convW ω) sh s s' v) u
  rw [s1]
  refine s2.trans ?_
  simp only [s3]
  rw [integral_const, probReal_univ, one_smul]

/-- The doubled index: the corner `(x, false)` and the middle `(x, true)` of each coarse bond. -/
def shD (x : X × Bool) : X × Bool := if x.2 then (sh x.1, false) else (x.1, true)

/-- The product of the two halves. -/
def joinF (s : X × Bool → SUN 2) (x : X) : SUN 2 := s (x, false) * s (x, true)

/-- An integral that sees only the links on the image of an injective map. -/
theorem integral_sel {I K : Type} [Fintype I] [Fintype K] {ι : K → I} (hι : Function.Injective ι) {G : (K → SUN 2) → ℝ} (hG : Continuous G) :
    ∫ U, G (fun k => U (ι k)) ∂hM I = ∫ V, G V ∂hM K := by
  rw [integral_ovr hι (F := fun U => G fun k => U (ι k)) (hG.comp (by fun_prop))]
  simp only [ovr_in hι]
  simp

theorem inner_step (s s' U : X × Bool → SUN 2) : ∫ c, rowF ω (shD sh) s s' (ovr (fun x : X => (x, true)) U c) ∂hM X =
    rowF (convW ω) sh (joinF s) (joinF s') fun x => U (x, false) := by
  have hι : Function.Injective fun x : X => (x, true) := fun _ _ h => congrArg Prod.fst h
  have hout : ∀ (c : X → SUN 2) (x : X), ovr (fun x : X => (x, true)) U c (x, false) = U (x, false) := fun c x =>
    ovr_out U c fun k h => by simpa using congrArg Prod.snd h
  have hin : ∀ (c : X → SUN 2) (x : X), ovr (fun x : X => (x, true)) U c (x, true) = c x := fun c x => ovr_in hι U c x
  have e : ∀ c : X → SUN 2, rowF ω (shD sh) s s' (ovr (fun x : X => (x, true)) U c) =
      ∏ x, (ω.w ((s (x, true) * U (sh x, false) * (s' (x, true))⁻¹) * (c x)⁻¹) *
        ω.w (c x * ((s' (x, false))⁻¹ * (U (x, false))⁻¹ * s (x, false)))) := fun c => by
    unfold rowF
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun x _ => ?_
    rw [Fintype.prod_bool]
    simp only [shD, if_true, Bool.false_eq_true, if_false, hin, hout]
    rw [show s (x, false) * c x * (s' (x, false))⁻¹ * (U (x, false))⁻¹ = s (x, false) * (c x * (s' (x, false))⁻¹ * (U (x, false))⁻¹) by group,
      w_comm ω (s (x, false))]
    simp only [mul_assoc]
  simp only [e]
  rw [prod_glue ω (fun x => s (x, true) * U (sh x, false) * (s' (x, true))⁻¹) fun x => (s' (x, false))⁻¹ * (U (x, false))⁻¹ * s (x, false)]
  unfold rowF
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [show s (x, true) * U (sh x, false) * (s' (x, true))⁻¹ * ((s' (x, false))⁻¹ * (U (x, false))⁻¹ * s (x, false)) =
    (s (x, true) * U (sh x, false) * (s' (x, true))⁻¹ * (s' (x, false))⁻¹ * (U (x, false))⁻¹) * s (x, false) by group, w_comm (convW ω)]
  simp only [joinF, mul_inv_rev, mul_assoc]

/-- **On the doubled slice, `ω` is `ω * ω` on the joined slice**: each middle link lies on two plaquettes. -/
theorem space_step (s s' : X × Bool → SUN 2) : kerF ω (shD sh) s s' = kerF (convW ω) sh (joinF s) (joinF s') := by
  have hι : Function.Injective fun x : X => (x, true) := fun _ _ h => congrArg Prod.fst h
  have hι' : Function.Injective fun x : X => (x, false) := fun _ _ h => congrArg Prod.fst h
  have h1 := integral_ovr hι (F := fun U => rowF ω (shD sh) s s' U) (cont_row ω (shD sh) continuous_const continuous_const continuous_id)
  simp only [inner_step] at h1
  exact h1.trans (integral_sel hι' (G := fun V => rowF (convW ω) sh (joinF s) (joinF s') V)
    (cont_row (convW ω) sh continuous_const continuous_const continuous_id))

/-- Relabelling. -/
theorem kerF_relabel {Y : Type} [Fintype Y] (shY : Y → Y) (e : Y ≃ X) (h : ∀ y, e (shY y) = sh (e y)) (s s' : X → SUN 2) :
    kerF ω sh s s' = kerF ω shY (fun y => s (e y)) fun y => s' (e y) := by
  unfold kerF
  rw [← integral_sel e.injective (G := fun V => rowF ω shY (fun y => s (e y)) (fun y => s' (e y)) V)
    (cont_row ω shY continuous_const continuous_const continuous_id)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  unfold rowF
  rw [← Equiv.prod_comp e]
  exact Finset.prod_congr rfl fun y _ => by dsimp only; rw [h]

end rows

/-! ## The slices of the 2D lattice -/

/-- The transfer kernel of the 2D theory with the weight `ω` on slices of side `L`. -/
def ker2 (ω : PlaqWeight 2) (L : ℕ) [NeZero L] : C(Slice L × Slice L, ℝ) := ⟨fun p => kerF ω (fun x : Fin L => x + 1) p.1 p.2, continuous_kerF ω _⟩

/-- The transfer operator. -/
def trans2 (ω : PlaqWeight 2) (L : ℕ) [NeZero L] : L2 (YMCentre.Toy2D.sliceHaar L) →L[ℝ] L2 (YMCentre.Toy2D.sliceHaar L) :=
  kerOp (YMCentre.Toy2D.sliceHaar L) (ker2 ω L)

/-- The weight of a plaquette of doubled side. No power is taken: there is nothing to move. -/
def dec2 (ω : PlaqWeight 2) : PlaqWeight 2 := convW (convW ω)

section fin

variable (m : ℕ) [NeZero m] [NeZero (2 * m)]

/-- `(y, e) ↦ 2y + e`. -/
def fine2 (x : Fin m × Bool) : Fin (2 * m) := ⟨2 * x.1.val + x.2.toNat, by have := x.1.isLt; have := Bool.toNat_le x.2; omega⟩

theorem fine2_bij : Function.Bijective (fine2 m) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => ?_, by simp [mul_comm]⟩
  have h1 : 2 * x.1.val + x.2.toNat = 2 * y.1.val + y.2.toNat := congrArg Fin.val h
  obtain ⟨⟨a, ha⟩, b⟩ := x
  obtain ⟨⟨c, hc⟩, d⟩ := y
  cases b <;> cases d <;> simp at h1 ⊢ <;> omega

def fineE2 : Fin m × Bool ≃ Fin (2 * m) := Equiv.ofBijective _ (fine2_bij m)

theorem fine2_step (x : Fin m × Bool) : fineE2 m (shD (fun y : Fin m => y + 1) x) = fineE2 m x + 1 := by
  obtain ⟨⟨y, hy⟩, b⟩ := x
  refine Fin.ext ?_
  have h1 : ∀ (n : ℕ) [NeZero n] (z : Fin n), (z + 1).val = (z.val + 1) % n := fun n _ z => by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rw [h1]
  cases b
  · show 2 * y + 1 = (2 * y + 0 + 1) % (2 * m)
    rw [Nat.mod_eq_of_lt (by omega)]
  · show 2 * ((⟨y, hy⟩ : Fin m) + 1).val + 0 = (2 * y + 1 + 1) % (2 * m)
    rw [h1]
    show 2 * ((y + 1) % m) + 0 = _
    rw [show 2 * y + 1 + 1 = 2 * (y + 1) by ring, Nat.mul_mod_mul_left, add_zero]

/-- The coarse slice: products of successive pairs of links. -/
def join2 : C(Slice (2 * m), Slice m) := ⟨fun s => joinF fun x => s (fineE2 m x), by unfold joinF; fun_prop⟩

/-- **Two steps on the side `2m` with `ω` are one step on the side `m` with `dec2 ω`, on the joined slices.** -/
theorem two_steps (ω : PlaqWeight 2) (s s' : Slice (2 * m)) :
    comp (YMCentre.Toy2D.sliceHaar (2 * m)) (ker2 ω (2 * m)) (ker2 ω (2 * m)) (s, s') = ker2 (dec2 ω) m (join2 m s, join2 m s') := by
  have h1 : comp (YMCentre.Toy2D.sliceHaar (2 * m)) (ker2 ω (2 * m)) (ker2 ω (2 * m)) (s, s') = kerF (convW ω) (fun x : Fin (2 * m) => x + 1) s s' :=
    time_step ω _ s s'
  rw [h1, kerF_relabel (convW ω) _ (shD fun y : Fin m => y + 1) (fineE2 m) (fine2_step m), space_step]
  rfl

theorem integral_join2 (F : C(Slice m, ℝ)) : ∫ s, F (join2 m s) * (1 : C(Slice (2 * m), ℝ)) s ^ 2 ∂YMCentre.Toy2D.sliceHaar (2 * m) =
    ∫ v, F v ∂YMCentre.Toy2D.sliceHaar m := by
  have hι : Function.Injective fun y : Fin m => (y, true) := fun _ _ h => congrArg Prod.fst h
  have hι' : Function.Injective fun y : Fin m => (y, false) := fun _ _ h => congrArg Prod.fst h
  have cJ : Continuous fun U : Fin m × Bool → SUN 2 => F (joinF U) := F.continuous.comp (by unfold joinF; fun_prop)
  have h1 : ∫ s, F (join2 m s) ∂hM (Fin (2 * m)) = ∫ U, F (joinF U) ∂hM (Fin m × Bool) :=
    integral_sel (fineE2 m).injective (G := fun U => F (joinF U)) cJ
  have hout : ∀ (U : Fin m × Bool → SUN 2) (c : Fin m → SUN 2) (y : Fin m), ovr (fun y : Fin m => (y, true)) U c (y, false) = U (y, false) :=
    fun U c y => ovr_out U c fun k h => by simpa using congrArg Prod.snd h
  have h2 : ∀ U : Fin m × Bool → SUN 2, ∫ c, F (joinF (ovr (fun y : Fin m => (y, true)) U c)) ∂hM (Fin m) = ∫ v, F v ∂hM (Fin m) := fun U => by
    have e : ∀ c, joinF (ovr (fun y : Fin m => (y, true)) U c) = (fun y => U (y, false)) * c := fun c => funext fun y => by
      show ovr _ U c (y, false) * ovr _ U c (y, true) = _
      rw [hout, ovr_in hι]; rfl
    simp only [e]
    exact integral_mul_left_eq_self (μ := hM (Fin m)) (fun c => F c) _
  simp only [ContinuousMap.one_apply, one_pow, mul_one]
  refine h1.trans ?_
  rw [integral_ovr hι cJ]
  simp only [h2]
  simp
  rfl

local instance factTwo' : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩

theorem ker2_symm (ω : PlaqWeight 2) (L : ℕ) [NeZero L] (s s' : Slice L) : ker2 ω L (s, s') = ker2 ω L (s', s) := kerF_symm ω _ s s'

theorem ker2_pos (ω : PlaqWeight 2) (L : ℕ) [NeZero L] (p : Slice L × Slice L) : 0 < ker2 ω L p := kerF_pos ω _ p.1 p.2

/-- **One doubling in two dimensions is exact.** -/
theorem doubling2D_iff (ω : PlaqWeight 2) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    HasRatio (trans2 (dec2 ω) m) r ↔ HasRatio (trans2 ω (2 * m)) (Real.sqrt r) := by
  set μ := YMCentre.Toy2D.sliceHaar (2 * m)
  have hpull := hasRatio_pull μ (YMCentre.Toy2D.sliceHaar m) (KA := comp μ (ker2 ω (2 * m)) (ker2 ω (2 * m))) (KB := ker2 (dec2 ω) m) (join2 m) 1
    (integral_join2 m) (fun s s' => by rw [two_steps]; simp)
    (fun s s' => by rw [two_steps, two_steps, ker2_symm]) (ker2_symm (dec2 ω) m) (fun p => by
      obtain ⟨s, s'⟩ := p; rw [two_steps]; exact ker2_pos _ _ _) (ker2_pos _ _) hr0 hr
  have hs := kerOp_symm μ (ker2_symm ω (2 * m))
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := Slice (2 * m) × Slice (2 * m))) (ker2 ω (2 * m)).continuous.continuousOn
  obtain ⟨r₀, -, hr₀, hap⟩ := exists_hasRatio_symm μ (ker2_symm ω (2 * m)) (ker2_pos ω (2 * m) p) fun q => hp (Set.mem_univ q)
  unfold trans2
  rw [← hpull, kerOp_comp]
  constructor
  · exact RH.MagneticPath.hasRatio_sqrt (kerOp_compact μ _) hs ⟨r₀, hr₀, hap⟩ hr0
  · rintro ⟨l, Ω, hl, hΩ, hT, hf⟩
    refine ⟨l * l, Ω, by positivity, hΩ, by rw [ContinuousLinearMap.comp_apply, hT, map_smul, hT, smul_smul], fun f h0 => ?_⟩
    have h1 : inner ℝ Ω (kerOp μ (ker2 ω (2 * m)) f) = 0 := by
      have := hs Ω f
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, hT, inner_smul_left, h0, mul_zero]
    calc _ ≤ Real.sqrt r * l * ‖kerOp μ (ker2 ω (2 * m)) f‖ := hf _ h1
      _ ≤ Real.sqrt r * l * (Real.sqrt r * l * ‖f‖) := mul_le_mul_of_nonneg_left (hf f h0) (by positivity)
      _ = Real.sqrt r * Real.sqrt r * (l * l) * ‖f‖ := by ring
      _ = _ := by rw [Real.mul_self_sqrt hr0]

/-- In rates. -/
theorem doubling2D_rate (ω : PlaqWeight 2) {δ : ℝ} (hδ : 0 < δ) :
    HasRatio (trans2 (dec2 ω) m) (Real.exp (-δ)) ↔ HasRatio (trans2 ω (2 * m)) (Real.exp (-(δ / 2))) := by
  rw [doubling2D_iff m ω (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_neg_of_pos hδ)), ← Real.exp_half]
  congr! 2; ring

end fin

/-! ## The chain -/

/-- The 2D form of `MoveRateAt`. -/
def Doubles2D (ω : PlaqWeight 2) (f : ℝ) (N : ℕ) : Prop :=
  ∀ (m : ℕ) [NeZero m] [NeZero (2 * m)], N ≤ m → ∀ δ : ℝ, 0 < δ →
    HasRatio (trans2 (dec2 ω) m) (Real.exp (-δ)) → HasRatio (trans2 ω (2 * m)) (Real.exp (-(f * δ / 2)))

/-- **Every weight, every side, factor `1`.** -/
theorem doubles2D (ω : PlaqWeight 2) : Doubles2D ω 1 0 := fun m _ _ _ δ hδ h => by
  rw [one_mul]; exact (doubling2D_rate m ω hδ).1 h

/-- **The whole flow in two dimensions**: the statement of `MoveRateAbove` with any number of steps `K β`, `η = 0` and `κ = 1`. -/
theorem moveRate2D (K : ℝ → ℕ) : ∃ (η : ℕ → ℝ) (κ : ℝ), 0 < κ ∧ (∀ j, η j < 1) ∧ (∀ k, κ ≤ ∏ j ∈ Finset.range k, (1 - η j)) ∧
    ∀ (β : ℝ) (hβ : 0 ≤ β) (i : ℕ), i < K β → ∃ N : ℕ, Doubles2D (dec2^[i] (wilson 2 hβ)) (1 - η (K β - 1 - i)) N :=
  ⟨fun _ => 0, 1, one_pos, fun _ => one_pos, fun k => by simp, fun β hβ i _ => ⟨0, by rw [sub_zero]; exact doubles2D _⟩⟩

/-- **`K` doublings lose nothing.** -/
theorem chain2D_iff (K : ℕ) : ∀ (ω : PlaqWeight 2) (m : ℕ) [NeZero m] [NeZero (2 ^ K * m)] {δ : ℝ}, 0 < δ →
    (HasRatio (trans2 (dec2^[K] ω) m) (Real.exp (-δ)) ↔ HasRatio (trans2 ω (2 ^ K * m)) (Real.exp (-(δ / 2 ^ K)))) := by
  induction K with
  | zero =>
    intro ω m _ _ δ _
    have key : ∀ (L : ℕ) [NeZero L], L = m → (HasRatio (trans2 ω m) (Real.exp (-δ)) ↔ HasRatio (trans2 ω L) (Real.exp (-δ))) := fun L _ hL => by
      subst hL; exact Iff.rfl
    rw [show δ / 2 ^ 0 = δ by simp]
    exact key (2 ^ 0 * m) (by simp)
  | succ K ih =>
    intro ω m _ _ δ hδ
    have : NeZero (2 ^ K * m) := ⟨mul_ne_zero (by positivity) (NeZero.ne m)⟩
    have : NeZero (2 * (2 ^ K * m)) := ⟨mul_ne_zero two_ne_zero (NeZero.ne _)⟩
    rw [Function.iterate_succ_apply, ih (dec2 ω) m hδ, doubling2D_rate (2 ^ K * m) ω (by positivity), div_div, ← pow_succ]
    have key : ∀ (L : ℕ) [NeZero L], L = 2 * (2 ^ K * m) → (HasRatio (trans2 ω (2 * (2 ^ K * m))) (Real.exp (-(δ / 2 ^ (K + 1)))) ↔
        HasRatio (trans2 ω L) (Real.exp (-(δ / 2 ^ (K + 1))))) := fun L _ hL => by subst hL; exact Iff.rfl
    exact key (2 ^ (K + 1) * m) (by ring)

/-! ## Wilson's weight -/

/-- The kernel with Wilson's weight is the one of `WilsonSlice.lean`, up to a constant. -/
theorem ker2_wilson {β : ℝ} (hβ : 0 ≤ β) (L : ℕ) [NeZero L] : ker2 (wilson 2 hβ) L = Real.exp (-β) ^ L • sliceKer L β := by
  ext p
  show ∫ u, ∏ x : Fin L, (wilson 2 hβ).w (p.1 x * u (x + 1) * (p.2 x)⁻¹ * (u x)⁻¹) ∂hM (Fin L) = Real.exp (-β) ^ L * sliceKer L β (p.1, p.2)
  rw [sliceKer_apply, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [wilson_w]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- The ratio of Wilson's 2D theory, in the notation of this file. -/
theorem wilson2D_hasRatio {β : ℝ} (hβ : 0 < β) (m : ℕ) : HasRatio (trans2 (wilson 2 hβ.le) (m + 1)) (cHat β 1 ^ (m + 1)) := by
  obtain ⟨l, Ω, hl, hΩ, hT, hf⟩ := sliceKer_hasRatio hβ m
  unfold trans2
  rw [ker2_wilson hβ.le, kerOp_smul]
  have hc : 0 < Real.exp (-β) ^ (m + 1) := by positivity
  refine ⟨Real.exp (-β) ^ (m + 1) * l, Ω, by positivity, hΩ, ?_, fun f h0 => ?_⟩
  · rw [smul_apply, hT, smul_smul]
  · rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    calc _ ≤ Real.exp (-β) ^ (m + 1) * (cHat β 1 ^ (m + 1) * l * ‖f‖) := mul_le_mul_of_nonneg_left (hf f h0) hc.le
      _ = _ := by ring

/-- **The chain is not empty**: from Wilson's weight at any `β > 0`, after any number `K` of doublings the theory on the side `m` has a gap
`δ > 0`, and the side `2^K m` of Wilson's theory then has the ratio `e^{-δ/2^K}`. -/
theorem wilson_chain {β : ℝ} (hβ : 0 < β) (K m : ℕ) [NeZero m] [NeZero (2 ^ K * m)] : ∃ δ : ℝ, 0 < δ ∧
    HasRatio (trans2 (dec2^[K] (wilson 2 hβ.le)) m) (Real.exp (-δ)) ∧ HasRatio (trans2 (wilson 2 hβ.le) (2 ^ K * m)) (Real.exp (-(δ / 2 ^ K))) := by
  have h0 : 0 < cHat β 1 := cHat_pos hβ 1
  have h1 : cHat β 1 < 1 := cHat_one_lt_one hβ
  have hn : 0 < 2 ^ K * m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hlog : 0 < -Real.log (cHat β 1) := neg_pos.2 (Real.log_neg h0 h1)
  have hδ : 0 < 2 ^ K * ((2 ^ K * m : ℕ) * -Real.log (cHat β 1)) := by
    have : (0 : ℝ) < (2 ^ K * m : ℕ) := by exact_mod_cast hn
    positivity
  have h2 : HasRatio (trans2 (wilson 2 hβ.le) (2 ^ K * m)) (Real.exp (-(2 ^ K * ((2 ^ K * m : ℕ) * -Real.log (cHat β 1)) / 2 ^ K))) := by
    have e : Real.exp (-(2 ^ K * ((2 ^ K * m : ℕ) * -Real.log (cHat β 1)) / 2 ^ K)) = cHat β 1 ^ (2 ^ K * m) := by
      rw [mul_div_cancel_left₀ _ (by positivity), mul_neg, neg_neg, Real.exp_nat_mul, Real.exp_log h0]
    rw [e]
    obtain ⟨n, hn'⟩ : ∃ n, 2 ^ K * m = n + 1 := ⟨2 ^ K * m - 1, by omega⟩
    have key : ∀ (L : ℕ) [NeZero L], L = n + 1 → HasRatio (trans2 (wilson 2 hβ.le) L) (cHat β 1 ^ L) := fun L _ hL => by
      subst hL; exact wilson2D_hasRatio hβ n
    exact key _ hn'
  exact ⟨_, hδ, (chain2D_iff K (wilson 2 hβ.le) m hδ).2 h2, h2⟩

end RH.FixedBox

#print axioms RH.FixedBox.time_step
#print axioms RH.FixedBox.space_step
#print axioms RH.FixedBox.doubling2D_iff
#print axioms RH.FixedBox.doubles2D
#print axioms RH.FixedBox.moveRate2D
#print axioms RH.FixedBox.chain2D_iff
#print axioms RH.FixedBox.wilson_chain
