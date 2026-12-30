import Vendor.Whole.Dec29.YMLight.Bridge
import Vendor.Whole.Dec25.WeakCoupling.FirstOrder
import Vendor.Whole.Dec25.CircleBox.Shared
import Vendor.Whole.Dec24.TorusContinuum.SpectralTorus

/-!
# The Migdal–Kadanoff boxes are sums of powers: the doubling machinery applies to every step of the flow

Tom, 2026-12-30: "Build it": the transfer-operator structure of the box partition function of the Migdal–Kadanoff iterates, so that
the purity-doubling machinery built for Wilson's box applies to them.

**Used by name.** `RH.WeakCoupling.mkIter_nonneg` (the transfer operator `transferW (mkIter i (wilson 2 hβ)) L` is positive at every
step of the flow), `hasRoot_convW` (a convolution square has a root), `mkIter_zero`, `mkIter_succ`, `partW`, `prodW`, `linkM`,
`partW_relabel`; `RH.HurwitzGauge.HasRoot`, `gram_form_nonneg`, `integrable_cpt` (the Gram positivity of `transferW_nonneg`),
`kernelW_symm`, `transferW`; `RH.YMLight.partW_time` (the weighted box on `ℤ/n × S` is the cyclic integral of `siteKernelW ω sh`),
`siteKernelW`, `sHalf`, `stepW`, `tWt`, `boxW_cube`, `prod_planes4`; `RH.SameTable.boxW`, `boxW_pos`, `boxW_wilson`;
`RH.TransferOperator.hasSum_eigenvalues`, `inner_kerOp`, `integrable_L2`; `RH.OneBox.Spectral`, `Box`, `box_boxZ`, `planes_perm`,
`plaq4`, `turn`, `tPlaq`, `timeSh`, `sliceSh`, `boxSh`, `rungHaar_mul_left`, `rungLeft`, `rungHaar_inv`, `rungInv`, `Box.purity_cube`;
`RH.GravityLaw.CircleBox.box_twoWay`, `TwoWay`; `RH.TorusContinuum.spectral_sq_succ_le` (a sum of powers is log-convex).

**New here.**
* `spectral_cube_mkIter`: `n ↦ boxW (mkIter k (wilson 2 hβ)) n L L L` is a sum of powers `∑ λ_i^n` with `λ_i ≥ 0`: the eigenvalues of
  `kernelW (mkIter k (wilson 2 hβ)) L` (`hasSum_eigenvalues`), nonnegative by `mkIter_nonneg`, traced by `boxW_cube`.
* `siteKernelW_nonneg`: on **any** slice `S` with shifts `sh`, a weight with a root has a positive weighted transfer operator. This is
  `transferW_nonneg` with the cube's `sliceRotate` replaced by the slice's `turn sh`: the time links rotate the two slices
  independently, so the kernel of one step is a Gram kernel (`stepW_gram`). `siteKernelW_symm`: the kernel is symmetric for every
  weight.
* `spectral_partW`, `boxW_time`: so the box `t × a × b × c` of a weight with a root is a sum of powers in its period.
* `partW_congr`: the weighted partition function does not see a relabelling of the sites and an exchange of the four directions (the
  products over the six planes as exponentials of sums, then `planes_perm`); so `boxW` is symmetric in its four sides.
* **`box_of_root`**: `Box (boxW ω)` for every weight with a root. **`box_mkIter`**: `Box (boxW (mkIter k (wilson 2 hβ)))` for every
  `k` and `β ≥ 0` (at `k = 0` it is `box_boxZ` through `boxW_wilson`; at `k + 1` the weight is a convolution square).
  **`twoWay_mkIter`**: `TwoWay fun t a => boxW (mkIter k (wilson 2 hβ)) t a b c`. **`purity_cube_mkIter`**: one box of the `k`-th
  weight with defect `defB ≤ u ≤ 1/80` gives purity `≥ 1 − (80u)^{2^{j+1}}/80` at every larger side, for that weight.
* `purity_le_succ`, **`purity_mono`**: for any sum of powers with positive values the purity `z(2n)/z(n)²` is non-decreasing in
  `n ≥ 2`: with `r(k) = z(k+1)/z(k)` non-decreasing (log-convexity), `z(2n+2)/z(2n) = r(2n) r(2n+1) ≥ r(n)²`.
  **`purity_mkIter_mono`**: so at a fixed slice `a × b × c` the purity of every Migdal–Kadanoff box only grows with the period.

**What it teaches.** The whole flow from Wilson's weight stays inside the class of theories with a positive transfer operator in every
direction, so every one of its boxes carries the four-direction doubling criterion (`Box.scale`, `Box.whole`, `Box.purity_cube`) and
the two-way criterion of the circle. A small box of a coarse weight therefore condenses that weight's lattice at every larger side;
and at fixed spatial sides a longer period can only purify a box, never spoil it: impurity comes from the spatial sides, not from time.

**Test for triviality.** `spectral_cube_mkIter` is the join of three proved theorems. `siteKernelW_nonneg` is the tree's Gram
argument on a general slice, with nothing new in the method. `partW_congr` is `siteZ_congr` for products. `purity_mono` is new
content about sums of powers, not in the tree (`RH.YmChainJoins.purity_later` is weaker: it gives `(1 − v)²` at later periods
from `1 − v`, `v < 1/2`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.MKSpectral

open MeasureTheory Filter Topology StatementsV3 RH.HurwitzGauge RH.TransferOperator RH.OneBox RH.WeakCoupling RH.SameTable
  RH.YMLight

/-! ## 1. The cube, from the positivity along the flow -/

/-- **The cubic Migdal–Kadanoff box is a sum of powers in its period**, with the eigenvalues of the weighted transfer kernel, which are
nonnegative at every step of the flow. -/
theorem spectral_cube_mkIter {β : ℝ} (hβ : 0 ≤ β) (k L : ℕ) [NeZero L] :
    Spectral fun n => boxW (mkIter k (wilson 2 hβ)) n L L L := by
  obtain ⟨ι, -, e, lam, he, hs⟩ := hasSum_eigenvalues (sliceHaar 2 L) (K := kernelW (mkIter k (wilson 2 hβ)) L)
    (kernelW_symm (mkIter k (wilson 2 hβ)))
  refine ⟨ι, lam, fun i => ?_, fun n hn => ?_⟩
  · have h0 : 0 ≤ inner ℝ (e i) (kerOp (sliceHaar 2 L) (kernelW (mkIter k (wilson 2 hβ)) L) (e i)) :=
      mkIter_nonneg hβ k L (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h0
    simpa using h0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    show HasSum _ (boxW (mkIter k (wilson 2 hβ)) (m + 2) L L L)
    rw [boxW_cube]
    exact hs m

/-! ## 2. Any slice: the weighted transfer kernel is symmetric, and positive for a weight with a root -/

section slice

variable {S : Type} [Fintype S] (sh : Fin 3 → S → S)

theorem tWt_symm (ω : PlaqWeight 2) (U V : Links 2 S) (W : Rungs 2 S) :
    tWt ω sh V (fun x => (W x)⁻¹) U = tWt ω sh U W V := by
  unfold tWt
  refine Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun i _ => ?_
  rw [← ω.inv (tPlaq sh U W V x i)]
  have h : (tPlaq sh U W V x i)⁻¹ = (W x) * ((W x)⁻¹ * (U x i * W (sh i x) * (V x i)⁻¹)) * (W x)⁻¹ := by
    unfold tPlaq; group
  rw [h, ω.conj]
  congr 1
  unfold tPlaq; group

theorem stepW_symm (ω : PlaqWeight 2) (U V : Links 2 S) : stepW ω sh U V = stepW ω sh V U := by
  unfold stepW
  rw [← rungHaar_inv.integral_comp' (f := rungInv 2 S)]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  show tWt ω sh U (fun x => (W x)⁻¹) V = _
  rw [tWt_symm]

/-- **The weighted transfer kernel of any slice is symmetric.** -/
theorem siteKernelW_symm (ω : PlaqWeight 2) (U V : Links 2 S) : siteKernelW ω sh (U, V) = siteKernelW ω sh (V, U) := by
  rw [siteKernelW_apply, siteKernelW_apply, stepW_symm]
  ring

/-- The root on every link of a turned slice. -/
def rootProdS (R : SUN 2 → ℝ) (A : Rungs 2 S) (U K : Links 2 S) : ℝ :=
  ∏ x : S, ∏ i : Fin 3, R (turn sh A U x i * K x i)

theorem continuous_rootProdS {R : SUN 2 → ℝ} (hR : Continuous R) :
    Continuous fun p : Rungs 2 S × Links 2 S × Links 2 S => rootProdS sh R p.1 p.2.1 p.2.2 := by
  unfold rootProdS turn
  exact continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun i _ => hR.comp (by fun_prop)

/-- The mean of `rootProdS` over the rotations of the slice. -/
def rootMeanS (R : SUN 2 → ℝ) (U K : Links 2 S) : ℝ := ∫ A, rootProdS sh R A U K ∂rungHaar 2 S

theorem continuous_rootMeanS {R : SUN 2 → ℝ} (hR : Continuous R) :
    Continuous fun p : Links 2 S × Links 2 S => rootMeanS sh R p.1 p.2 := by
  unfold rootMeanS
  have h := continuous_parametric_integral_of_continuous (μ := rungHaar 2 S) (s := Set.univ)
    (f := fun (p : Links 2 S × Links 2 S) (A : Rungs 2 S) => rootProdS sh R A p.1 p.2)
    ((continuous_rootProdS sh hR).comp
      (f := fun q : (Links 2 S × Links 2 S) × Rungs 2 S => (q.2, q.1.1, q.1.2)) (by fun_prop)) isCompact_univ
  simpa using h

theorem tWt_turn {ω : PlaqWeight 2} {R : SUN 2 → ℝ}
    (hr : ∀ g h, ω.w (h * g⁻¹) = ∫ k, R (h * k) * R (g * k) ∂sunHaar 2) (A B : Rungs 2 S) (U V : Links 2 S) :
    tWt ω sh U (fun x => (A x)⁻¹ * B x) V = ∫ K, rootProdS sh R B V K * rootProdS sh R A U K ∂linkHaar 2 S := by
  have e : ∀ (x : S) (i : Fin 3), ω.w (tPlaq sh U (fun x => (A x)⁻¹ * B x) V x i) =
      ∫ k, R (turn sh B V x i * k) * R (turn sh A U x i * k) ∂sunHaar 2 := fun x i => by
    rw [← hr, ← ω.conj (A x)]
    congr 1
    simp only [tPlaq, turn]; group
  unfold tWt rootProdS linkHaar
  simp only [e]
  have h1 : ∀ x : S, ∏ i : Fin 3, ∫ k, R (turn sh B V x i * k) * R (turn sh A U x i * k) ∂sunHaar 2 =
      ∫ κ : Fin 3 → SUN 2, ∏ i, (R (turn sh B V x i * κ i) * R (turn sh A U x i * κ i))
        ∂(Measure.pi fun _ : Fin 3 => sunHaar 2) := fun x =>
    (integral_fintype_prod_eq_prod (fun (i : Fin 3) (k : SUN 2) =>
      R (turn sh B V x i * k) * R (turn sh A U x i * k))).symm
  simp only [h1]
  rw [← integral_fintype_prod_eq_prod (fun (x : S) (κ : Fin 3 → SUN 2) =>
    ∏ i, (R (turn sh B V x i * κ i) * R (turn sh A U x i * κ i)))]
  refine integral_congr_ae (Eventually.of_forall fun K => ?_)
  simp only [Finset.prod_mul_distrib]

/-- **The kernel of one time step of any slice is a Gram kernel** when the weight has a root. -/
theorem stepW_gram {ω : PlaqWeight 2} {R : SUN 2 → ℝ} (hR : Continuous R)
    (hr : ∀ g h, ω.w (h * g⁻¹) = ∫ k, R (h * k) * R (g * k) ∂sunHaar 2) (U V : Links 2 S) :
    stepW ω sh U V = ∫ K, rootMeanS sh R U K * rootMeanS sh R V K ∂linkHaar 2 S := by
  have h1 : ∀ A : Rungs 2 S, stepW ω sh U V = ∫ B, tWt ω sh U (fun x => (A x)⁻¹ * B x) V ∂rungHaar 2 S := fun A =>
    ((rungHaar_mul_left fun x => (A x)⁻¹).integral_comp' (f := rungLeft fun x => (A x)⁻¹) fun W => tWt ω sh U W V).symm
  have hB : ∀ A : Rungs 2 S, stepW ω sh U V = ∫ K, rootMeanS sh R V K * rootProdS sh R A U K ∂linkHaar 2 S := fun A => by
    rw [h1 A]
    simp only [tWt_turn sh hr]
    rw [integral_integral_swap (f := fun (B : Rungs 2 S) (K : Links 2 S) => rootProdS sh R B V K * rootProdS sh R A U K)
      (integrable_cpt (((continuous_rootProdS sh hR).comp
        (f := fun q : Rungs 2 S × Links 2 S => (q.1, V, q.2)) (by fun_prop)).mul ((continuous_rootProdS sh hR).comp
        (f := fun q : Rungs 2 S × Links 2 S => (A, U, q.2)) (by fun_prop))))]
    refine integral_congr_ae (Eventually.of_forall fun K => ?_)
    simp only [rootMeanS, integral_mul_const]
  calc stepW ω sh U V = ∫ _A, stepW ω sh U V ∂rungHaar 2 S := by simp
    _ = ∫ A, ∫ K, rootMeanS sh R V K * rootProdS sh R A U K ∂linkHaar 2 S ∂rungHaar 2 S :=
        integral_congr_ae (Eventually.of_forall fun A => hB A)
    _ = ∫ K, ∫ A, rootMeanS sh R V K * rootProdS sh R A U K ∂rungHaar 2 S ∂linkHaar 2 S :=
        integral_integral_swap (f := fun (A : Rungs 2 S) (K : Links 2 S) => rootMeanS sh R V K * rootProdS sh R A U K)
          (integrable_cpt (((continuous_rootMeanS sh hR).comp
            (f := fun q : Rungs 2 S × Links 2 S => (V, q.2)) (by fun_prop)).mul ((continuous_rootProdS sh hR).comp
            (f := fun q : Rungs 2 S × Links 2 S => (q.1, U, q.2)) (by fun_prop))))
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun K => ?_)
        simp only [integral_const_mul]
        rw [mul_comm]; rfl

/-- **The weighted transfer operator of any slice is positive when the weight has a root.** -/
theorem siteKernelW_nonneg {ω : PlaqWeight 2} (h : HasRoot ω) (f : L2 (linkHaar 2 S)) :
    0 ≤ inner ℝ f (kerOp (linkHaar 2 S) (siteKernelW ω sh) f) := by
  obtain ⟨R, hR, hr⟩ := h
  let σ : C(Links 2 S, ℝ) := ⟨_, continuous_sHalf ω sh⟩
  have hφ : Integrable (fun U => sHalf ω sh U * f U) (linkHaar 2 S) :=
    (integrable_L2 _ f).bdd_mul (c := ‖σ‖) (continuous_sHalf ω sh).aestronglyMeasurable
      (Eventually.of_forall fun U => σ.norm_coe_le_norm U)
  have h1 := gram_form_nonneg (linkHaar 2 S) (continuous_rootMeanS sh hR) hφ
  rw [inner_kerOp]
  refine h1.trans_eq (integral_congr_ae (Eventually.of_forall fun p => ?_))
  show _ = siteKernelW ω sh (p.1, p.2) * _
  simp only
  rw [siteKernelW_apply, stepW_gram sh hR hr]
  ring

/-- **A weight with a root has a box that is a sum of powers in time**, on any slice. -/
theorem spectral_partW {ω : PlaqWeight 2} (h : HasRoot ω) {z : ℕ → ℝ}
    (hz : ∀ n [NeZero n], z n = partW ω (timeSh n sh) (fun _ _ => 1)) : Spectral z := by
  obtain ⟨ι, -, e, lam, he, hs⟩ := hasSum_eigenvalues (linkHaar 2 S) (K := siteKernelW ω sh) (siteKernelW_symm sh ω)
  refine ⟨ι, lam, fun i => ?_, fun n hn => ?_⟩
  · have h0 := siteKernelW_nonneg sh h (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h0
    simpa using h0
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hz (m + 2), partW_time]
    exact hs m

end slice

/-! ## 3. The four sides of a weighted box can be exchanged -/

/-- A product over the six planes does not see an exchange of the directions (for a positive symmetric factor). -/
theorem planes_perm_prod (f : Fin 4 → Fin 4 → ℝ) (hpos : ∀ μ ν, 0 < f μ ν) (hf : ∀ μ ν, f μ ν = f ν μ)
    (σ : Equiv.Perm (Fin 4)) :
    ∏ μ : Fin 4, ∏ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), f (σ μ) (σ ν) =
      ∏ μ : Fin 4, ∏ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), f μ ν := by
  have e : ∀ g : Fin 4 → Fin 4 → ℝ, (∀ μ ν, 0 < g μ ν) →
      ∏ μ : Fin 4, ∏ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), g μ ν =
        Real.exp (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), Real.log (g μ ν)) := fun g hg => by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun μ _ => ?_
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun ν _ => ?_
    rw [Real.exp_log (hg μ ν)]
  rw [e (fun μ ν => f (σ μ) (σ ν)) (fun μ ν => hpos _ _), e f hpos]
  congr 1
  exact planes_perm (fun μ ν => Real.log (f μ ν)) (fun μ ν => by rw [hf]) σ

theorem plaq4_w_swap {X : Type} (ω : PlaqWeight 2) (sh : Fin 4 → X → X) (U : X → Fin 4 → SUN 2) (x : X) (μ ν : Fin 4) :
    ω.w (plaq4 sh U x μ ν) = ω.w (plaq4 sh U x ν μ) := by
  rw [← ω.inv (plaq4 sh U x μ ν)]
  congr 1
  unfold plaq4
  group

/-- **Relabelling the sites and exchanging the directions** does not change the weighted partition function. -/
theorem partW_congr {X Y : Type} [Fintype X] [Fintype Y] (ω : PlaqWeight 2) (sh : Fin 4 → X → X) (shY : Fin 4 → Y → Y)
    (e : X ≃ Y) (σ : Equiv.Perm (Fin 4)) (h : ∀ μ x, e (sh μ x) = shY (σ μ) (e x)) :
    partW ω sh (fun _ _ => 1) = partW ω shY (fun _ _ => 1) := by
  have m1 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN 2) e).symm (linkM Y) (linkM X) :=
    (measurePreserving_piCongrLeft (fun _ : Y => Measure.pi fun _ : Fin 4 => sunHaar 2) e).symm _
  have m2 : MeasurePreserving
      (MeasurableEquiv.piCongrRight fun _ : X => (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN 2) σ).symm)
      (linkM X) (linkM X) :=
    measurePreserving_pi _ _ fun _ => (measurePreserving_piCongrLeft (fun _ : Fin 4 => sunHaar 2) σ).symm _
  have m := m2.comp m1
  unfold partW
  rw [← m.integral_comp' (f := (MeasurableEquiv.piCongrLeft (fun _ : Y => Fin 4 → SUN 2) e).symm.trans
    (MeasurableEquiv.piCongrRight fun _ : X => (MeasurableEquiv.piCongrLeft (fun _ : Fin 4 => SUN 2) σ).symm))]
  refine integral_congr_ae (Eventually.of_forall fun V => ?_)
  show prodW ω sh (fun _ _ => 1) (fun x μ => V (e x) (σ μ)) = prodW ω shY (fun _ _ => 1) V
  unfold prodW
  rw [← Equiv.prod_comp e]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only [pow_one]
  rw [← prod_planes4 (fun μ ν => ω.w (plaq4 sh (fun x μ => V (e x) (σ μ)) x μ ν)),
    ← prod_planes4 (fun μ ν => ω.w (plaq4 shY V (e x) μ ν)),
    ← planes_perm_prod (fun μ ν => ω.w (plaq4 shY V (e x) μ ν)) (fun _ _ => ω.w_pos _)
      (fun μ ν => plaq4_w_swap ω shY V (e x) μ ν) σ]
  refine Finset.prod_congr rfl fun μ _ => Finset.prod_congr rfl fun ν _ => ?_
  simp only [plaq4, h]

/-- The box in time slices. -/
theorem boxW_time (ω : PlaqWeight 2) (n a b c : ℕ) [NeZero n] :
    boxW ω n a b c = partW ω (timeSh n (sliceSh a b c)) (fun _ _ => 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  unfold boxW
  refine partW_relabel ω _ _ (Equiv.refl (Fin (m + 1) × Fin a × Fin b × Fin c)) (fun μ x => ?_)
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact Prod.ext (finRotate_apply x.1) rfl
  · rfl

/-! ## 4. The doubling criterion for every weight with a root, and along the whole flow -/

/-- **A weight with a root has a box that satisfies the four-direction doubling criterion.** -/
theorem box_of_root {ω : PlaqWeight 2} (h : HasRoot ω) : Box (boxW ω) where
  pos := boxW_pos ω
  spec a b c := spectral_partW (sliceSh a b c) h fun n _ => boxW_time ω n a b c
  swap₁ t a b c := by
    unfold boxW
    refine partW_congr ω _ _ ⟨fun p => (p.2.1, p.1, p.2.2), fun p => (p.2.1, p.1, p.2.2), fun _ => rfl, fun _ => rfl⟩
      (Equiv.swap 0 1) (fun μ x => ?_)
    fin_cases μ <;> rfl
  swap₂ t a b c := by
    unfold boxW
    refine partW_congr ω _ _
      ⟨fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2), fun p => (p.1, p.2.2.1, p.2.1, p.2.2.2), fun _ => rfl, fun _ => rfl⟩
      (Equiv.swap 1 2) (fun μ x => ?_)
    fin_cases μ <;> rfl
  swap₃ t a b c := by
    unfold boxW
    refine partW_congr ω _ _
      ⟨fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1), fun p => (p.1, p.2.1, p.2.2.2, p.2.2.1), fun _ => rfl, fun _ => rfl⟩
      (Equiv.swap 2 3) (fun μ x => ?_)
    fin_cases μ <;> rfl

/-- **Every box of the Migdal–Kadanoff flow from Wilson's weight satisfies the doubling criterion.** -/
theorem box_mkIter {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) : Box (boxW (mkIter k (wilson 2 hβ))) := by
  cases k with
  | zero =>
    have e : boxW (mkIter 0 (wilson 2 hβ)) = boxZ 2 β := by
      funext t a b c
      rw [mkIter_zero]
      exact boxW_wilson hβ t a b c
    rw [e]
    exact box_boxZ 2 hβ
  | succ k =>
    rw [mkIter_succ]
    exact box_of_root (hasRoot_convW _)

/-- **The time-direction spectral structure at every spatial box**, along the whole flow. -/
theorem spectral_mkIter {β : ℝ} (hβ : 0 ≤ β) (k a b c : ℕ) : Spectral fun t => boxW (mkIter k (wilson 2 hβ)) t a b c :=
  (box_mkIter hβ k).spec a b c

/-- **With two sides held, every Migdal–Kadanoff box is a `TwoWay`** in the period and one side. -/
theorem twoWay_mkIter {β : ℝ} (hβ : 0 ≤ β) (k b c : ℕ) : RH.GravityLaw.CircleBox.TwoWay fun t a => boxW (mkIter k (wilson 2 hβ)) t a b c :=
  RH.GravityLaw.CircleBox.box_twoWay (box_mkIter hβ k) b c

/-- **One box of the `k`-th weight gives the purity at every larger side, for that weight** (`Box.purity_cube`). -/
theorem purity_cube_mkIter {β : ℝ} (hβ : 0 ≤ β) (k : ℕ) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 80)
    (hd : defB (mkIter k (wilson 2 hβ)) L₀ ≤ u) {L : ℕ} (hL : 2 * L₀ ≤ L) :
    ∃ j : ℕ, 1 - 1 / 80 * (80 * u) ^ 2 ^ (j + 1) ≤
      boxW (mkIter k (wilson 2 hβ)) (2 * (2 ^ (j + 1) * L₀)) L L L / boxW (mkIter k (wilson 2 hβ)) (2 ^ (j + 1) * L₀) L L L ^ 2 :=
  (box_mkIter hβ k).purity_cube hL₀ hu0 hu (by unfold defB at hd; linarith) hL

/-! ## 5. The purity only grows with the period -/

theorem ratio_le_shift {z : ℕ → ℝ} (h : Spectral z) (hz : ∀ n, 2 ≤ n → 0 < z n) {k : ℕ} (hk : 2 ≤ k) (j : ℕ) :
    z (k + 1) / z k ≤ z (k + j + 1) / z (k + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine ih.trans ?_
    have h1 := RH.TorusContinuum.spectral_sq_succ_le h (n := k + j) (by omega)
    have a := hz (k + j) (by omega)
    have b := hz (k + j + 1) (by omega)
    rw [show k + (j + 1) + 1 = k + j + 2 by ring, show k + (j + 1) = k + j + 1 by ring, div_le_div_iff₀ a b]
    nlinarith [h1]

/-- One step: `z(2n)/z(n)² ≤ z(2n + 2)/z(n + 1)²`. -/
theorem purity_le_succ {z : ℕ → ℝ} (h : Spectral z) (hz : ∀ n, 2 ≤ n → 0 < z n) {n : ℕ} (hn : 2 ≤ n) :
    z (2 * n) / z n ^ 2 ≤ z (2 * (n + 1)) / z (n + 1) ^ 2 := by
  have a := hz n hn
  have b := hz (n + 1) (by omega)
  have c := hz (2 * n) (by omega)
  have d := hz (2 * n + 1) (by omega)
  have r1 := ratio_le_shift h hz hn n
  have r2 := ratio_le_shift h hz hn (n + 1)
  rw [show n + n + 1 = 2 * n + 1 by ring, show n + n = 2 * n by ring, div_le_div_iff₀ a c] at r1
  rw [show n + (n + 1) + 1 = 2 * (n + 1) by ring, show n + (n + 1) = 2 * n + 1 by ring, div_le_div_iff₀ a d] at r2
  rw [div_le_div_iff₀ (pow_pos a 2) (pow_pos b 2)]
  calc z (2 * n) * z (n + 1) ^ 2 = z (n + 1) * (z (n + 1) * z (2 * n)) := by ring
    _ ≤ z (n + 1) * (z (2 * n + 1) * z n) := mul_le_mul_of_nonneg_left r1 b.le
    _ = z n * (z (n + 1) * z (2 * n + 1)) := by ring
    _ ≤ z n * (z (2 * (n + 1)) * z n) := mul_le_mul_of_nonneg_left r2 a.le
    _ = z (2 * (n + 1)) * z n ^ 2 := by ring

/-- **The purity of a sum of powers is non-decreasing in the period.** -/
theorem purity_mono {z : ℕ → ℝ} (h : Spectral z) (hz : ∀ n, 2 ≤ n → 0 < z n) {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    z (2 * n) / z n ^ 2 ≤ z (2 * m) / z m ^ 2 := by
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (purity_le_succ h hz (hn.trans hm))

/-- **At a fixed slice the purity of every Migdal–Kadanoff box only grows with the period.** -/
theorem purity_mkIter_mono {β : ℝ} (hβ : 0 ≤ β) (k a b c : ℕ) {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m) :
    boxW (mkIter k (wilson 2 hβ)) (2 * n) a b c / boxW (mkIter k (wilson 2 hβ)) n a b c ^ 2 ≤
      boxW (mkIter k (wilson 2 hβ)) (2 * m) a b c / boxW (mkIter k (wilson 2 hβ)) m a b c ^ 2 :=
  purity_mono (spectral_mkIter hβ k a b c) (fun n _ => boxW_pos _ n a b c) hn hnm

end RH.MKSpectral

end

#print axioms RH.MKSpectral.spectral_cube_mkIter
#print axioms RH.MKSpectral.siteKernelW_symm
#print axioms RH.MKSpectral.stepW_gram
#print axioms RH.MKSpectral.siteKernelW_nonneg
#print axioms RH.MKSpectral.spectral_partW
#print axioms RH.MKSpectral.partW_congr
#print axioms RH.MKSpectral.boxW_time
#print axioms RH.MKSpectral.box_of_root
#print axioms RH.MKSpectral.box_mkIter
#print axioms RH.MKSpectral.spectral_mkIter
#print axioms RH.MKSpectral.twoWay_mkIter
#print axioms RH.MKSpectral.purity_cube_mkIter
#print axioms RH.MKSpectral.purity_le_succ
#print axioms RH.MKSpectral.purity_mono
#print axioms RH.MKSpectral.purity_mkIter_mono
