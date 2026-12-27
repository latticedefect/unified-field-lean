import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.MidSliceHellinger
import Vendor.Whole.Dec25.YmChainJoins.LoopCut
import Vendor.Whole.Dec23.OneBox.OneBox
import Vendor.Whole.Dec23.OneBox.Flux

/-!
# The doubled torus seen from the single one

Tom, 2026-12-27: "go please", to one coupling for two volumes.

`K` is a positive symmetric kernel on a compact space, `Z(n)` the trace of its `n`-th power. On the cycle of `2m` steps the points at the times `0` and `m` have the joint density `K_m(x, z)² / Z(2m)` (`jointD`) and each the density `K_{2m}(x, x)/Z(2m)` (`margD`). `dep` is the
`L¹` distance of the joint density from the product.

Seth Schultz's packet has the identity that is used (`YMCentre.Unrestricted.kernel_midSlice_hellinger_identity`): `1 − Z(4m)/Z(2m)²` is an average, over two independent points of the cycle of `2m` steps, of the Hellinger distance between the laws of the point opposite. So the longer cycle
is read off the shorter one.

* `iter_eq`: his powers of a kernel are the tree's (`fKernelPow`, `iter`).
* **`purity_ge`**: `1 − Z(4m)/Z(2m)² ≤ 2 · dep`.
* **`ratio_of_purity`**: `Z(2n)/Z(n)² ≥ 1 − u` with `u < 1/2` gives the operator the ratio `r`, `r^n = u/(1 − u)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.OwnTorus

open MeasureTheory RH.TransferOperator RH.OneBox YMCentre.Unrestricted

section Kernel

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (K : C(X × X, ℝ))

theorem iter_eq (n : ℕ) : iter μ K n = fKernelPow μ K n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := fKernelPow_add μ K 0 n
    rw [zero_add] at h
    rw [← h, fKernelPow_zero, ← ih]; rfl

theorem trZ_eq (n : ℕ) : trZ μ K n = fIteratedTrace μ K n := by unfold trZ fIteratedTrace; rw [iter_eq]

/-- The joint density of the points at the times `0` and `m` of the cycle of `2m` steps. -/
def jointD (m : ℕ) (x z : X) : ℝ := iter μ K (m - 1) (x, z) ^ 2 / trZ μ K (2 * m)

/-- The density of one point of the cycle. -/
def margD (m : ℕ) (x : X) : ℝ := iter μ K (2 * m - 1) (x, x) / trZ μ K (2 * m)

/-- **How far the two opposite points are from independent**, in `L¹`. -/
def dep (m : ℕ) : ℝ := ∫ x, ∫ z, |jointD μ K m x z - margD μ K m x * margD μ K m z| ∂μ ∂μ

theorem cont_jointD (m : ℕ) : Continuous fun p : X × X => jointD μ K m p.1 p.2 := ((iter μ K (m - 1)).continuous.pow 2).div_const _

theorem cont_margD (m : ℕ) : Continuous (margD μ K m) := ((iter μ K (2 * m - 1)).continuous.comp (continuous_id.prodMk continuous_id)).div_const _

theorem cont_gap (m : ℕ) : Continuous fun p : X × X => |jointD μ K m p.1 p.2 - margD μ K m p.1 * margD μ K m p.2| :=
  ((cont_jointD μ K m).sub (((cont_margD μ K m).comp continuous_fst).mul ((cont_margD μ K m).comp continuous_snd))).abs

theorem cont_inner {f : X × X → ℝ} (hf : Continuous f) : Continuous fun x => ∫ z, f (x, z) ∂μ := by
  refine ((comp μ ⟨f, hf⟩ 1).continuous.comp (continuous_id.prodMk continuous_id)).congr fun x => ?_
  show ∫ z, f (x, z) * 1 ∂μ = _
  simp only [mul_one]

variable {K}
variable [μ.IsOpenPosMeasure] [Nonempty X] (hK0 : ∀ x y, 0 < K (x, y)) (hK : ∀ x y, K (x, y) = K (y, x))

include hK0 in
theorem iter_pos' (n : ℕ) (x y : X) : 0 < iter μ K n (x, y) := by rw [iter_eq]; exact fKernelPow_pos μ hK0 n x y

include hK0 in
theorem trZ_pos' (n : ℕ) : 0 < trZ μ K n := by
  unfold trZ
  have hc : Continuous fun x => iter μ K (n - 1) (x, x) := (iter μ K (n - 1)).continuous.comp (continuous_id.prodMk continuous_id)
  exact integral_pos_of_integrable_nonneg_nonzero hc (cint μ hc) (fun x => (iter_pos' μ hK0 _ x x).le) (iter_pos' μ hK0 _ (Classical.arbitrary X) _).ne'

include hK0 in
theorem margD_pos (m : ℕ) (x : X) : 0 < margD μ K m x := div_pos (iter_pos' μ hK0 _ x x) (trZ_pos' μ hK0 _)

include hK0 in
theorem margD_int (m : ℕ) : ∫ x, margD μ K m x ∂μ = 1 := by
  unfold margD; rw [integral_div]; exact div_self (trZ_pos' μ hK0 (2 * m)).ne'

include hK in
theorem iter_sq (m : ℕ) (hm : 1 ≤ m) (x : X) : ∫ z, iter μ K (m - 1) (x, z) ^ 2 ∂μ = iter μ K (2 * m - 1) (x, x) := by
  have h := RH.YmChainJoins.iter_add μ K (m - 1) (m - 1) x x
  rw [show m - 1 + (m - 1) + 1 = 2 * m - 1 by omega] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show iter μ K (m - 1) (x, z) ^ 2 = iter μ K (m - 1) (x, z) * iter μ K (m - 1) (z, x)
  rw [sq, RH.YmChainJoins.iter_symm μ K hK (m - 1) z x]

include hK in
/-- The marginal of the joint density. -/
theorem jointD_int (m : ℕ) (hm : 1 ≤ m) (x : X) : ∫ z, jointD μ K m x z ∂μ = margD μ K m x := by
  unfold jointD margD; rw [integral_div, iter_sq μ hK m hm]

include hK in
theorem jointD_symm (m : ℕ) (x z : X) : jointD μ K m x z = jointD μ K m z x := by unfold jointD; rw [RH.YmChainJoins.iter_symm μ K hK]

theorem dep_nonneg (m : ℕ) : 0 ≤ dep μ K m := integral_nonneg fun _ => integral_nonneg fun _ => abs_nonneg _

include hK0 hK in
/-- **The purity at the period `2m`, from the cycle of `2m` steps alone.** -/
theorem purity_ge (m : ℕ) (hm : 1 ≤ m) : 1 - trZ μ K (2 * (2 * m)) / trZ μ K (2 * m) ^ 2 ≤ 2 * dep μ K m := by
  have hid := kernel_midSlice_hellinger_identity μ hK0 hK hm
  rw [← trZ_eq, ← trZ_eq] at hid
  have hρ : ∀ x, sliceMarginalDensity μ K m x = margD μ K m x := fun x => by unfold sliceMarginalDensity margD; rw [iter_eq, trZ_eq]
  have hp : ∀ x z, margD μ K m x * midSliceDensity μ K m x z = jointD μ K m x z := fun x z => by
    have h1 := iter_pos' μ hK0 (2 * m - 1) x x
    unfold margD midSliceDensity jointD
    rw [← iter_eq, ← iter_eq]; field_simp
  rw [hid]
  simp only [hρ]
  set φ : X → ℝ := fun x => ∫ z, |jointD μ K m x z - margD μ K m x * margD μ K m z| ∂μ with hφ
  have hφc : Continuous φ := cont_inner μ (cont_gap μ K m)
  have cρ := cont_margD μ K m
  -- the integrand, point by point
  have hpt : ∀ x y, margD μ K m x * margD μ K m y * (2 * midSliceHellingerSq μ K m x y - midSliceHellingerSq μ K m x y ^ 2) ≤ margD μ K m y * φ x + margD μ K m x * φ y := fun x y => by
    obtain ⟨-, -, hT⟩ := midSliceHellingerSq_bounds μ hK0 hK hm x y
    have a := margD_pos μ hK0 m x
    have b := margD_pos μ hK0 m y
    have ha := a.le
    have hb := b.le
    have c1 : ∀ u, Continuous fun z => |jointD μ K m u z - margD μ K m u * margD μ K m z| := fun u => (cont_gap μ K m).comp (continuous_const.prodMk continuous_id)
    have cj : ∀ u, Continuous fun z => jointD μ K m u z := fun u => (cont_jointD μ K m).comp (continuous_const.prodMk continuous_id)
    have hTV : margD μ K m x * margD μ K m y * (2 * midSliceTV μ K m x y) = ∫ z, |margD μ K m y * jointD μ K m x z - margD μ K m x * jointD μ K m y z| ∂μ := by
      unfold midSliceTV
      rw [← mul_assoc 2, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      show margD μ K m x * margD μ K m y * |midSliceDensity μ K m x z - midSliceDensity μ K m y z| = |margD μ K m y * jointD μ K m x z - margD μ K m x * jointD μ K m y z|
      rw [← hp x z, ← hp y z, show margD μ K m y * (margD μ K m x * midSliceDensity μ K m x z) - margD μ K m x * (margD μ K m y * midSliceDensity μ K m y z) =
        margD μ K m x * margD μ K m y * (midSliceDensity μ K m x z - midSliceDensity μ K m y z) by ring, abs_mul, abs_of_pos (mul_pos a b)]
    have hle : ∫ z, |margD μ K m y * jointD μ K m x z - margD μ K m x * jointD μ K m y z| ∂μ ≤ margD μ K m y * φ x + margD μ K m x * φ y := by
      rw [hφ]; simp only
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((cint μ (c1 x)).const_mul _) ((cint μ (c1 y)).const_mul _)]
      refine integral_mono (cint μ (((continuous_const.mul (cj x)).sub (continuous_const.mul (cj y))).abs)) (((cint μ (c1 x)).const_mul _).add ((cint μ (c1 y)).const_mul _)) fun z => ?_
      show |margD μ K m y * jointD μ K m x z - margD μ K m x * jointD μ K m y z| ≤
        margD μ K m y * |jointD μ K m x z - margD μ K m x * margD μ K m z| + margD μ K m x * |jointD μ K m y z - margD μ K m y * margD μ K m z|
      have q1 : margD μ K m y * |jointD μ K m x z - margD μ K m x * margD μ K m z| = |margD μ K m y * (jointD μ K m x z - margD μ K m x * margD μ K m z)| := by rw [abs_mul, abs_of_pos b]
      have q2 : margD μ K m x * |jointD μ K m y z - margD μ K m y * margD μ K m z| = |margD μ K m x * (jointD μ K m y z - margD μ K m y * margD μ K m z)| := by rw [abs_mul, abs_of_pos a]
      rw [q1, q2, show margD μ K m y * jointD μ K m x z - margD μ K m x * jointD μ K m y z =
        margD μ K m y * (jointD μ K m x z - margD μ K m x * margD μ K m z) - margD μ K m x * (jointD μ K m y z - margD μ K m y * margD μ K m z) by ring]
      exact abs_sub _ _
    calc _ ≤ margD μ K m x * margD μ K m y * (2 * midSliceTV μ K m x y) := mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (midSliceHellingerSq μ K m x y)]) (mul_nonneg ha hb)
      _ ≤ _ := hTV.trans_le hle
  -- the integrand is continuous
  have hF : Continuous fun p : X × X => margD μ K m p.1 * margD μ K m p.2 * (2 * midSliceHellingerSq μ K m p.1 p.2 - midSliceHellingerSq μ K m p.1 p.2 ^ 2) := by
    have hH : Continuous fun p : X × X => midSliceHellingerSq μ K m p.1 p.2 := by
      have e : (fun p : X × X => midSliceHellingerSq μ K m p.1 p.2) =
          fun p => 1 - iter μ K (2 * m - 1) (p.1, p.2) / Real.sqrt (iter μ K (2 * m - 1) (p.1, p.1) * iter μ K (2 * m - 1) (p.2, p.2)) := funext fun p => by
        rw [iter_eq, ← midSlice_bc_eq μ hK0 hK hm p.1 p.2]; ring
      rw [e]
      refine continuous_const.sub (((iter μ K (2 * m - 1)).continuous.comp (by fun_prop)).div ?_ fun p => (Real.sqrt_pos.2 (mul_pos (iter_pos' μ hK0 _ _ _) (iter_pos' μ hK0 _ _ _))).ne')
      exact (((iter μ K (2 * m - 1)).continuous.comp (by fun_prop)).mul ((iter μ K (2 * m - 1)).continuous.comp (by fun_prop))).sqrt
    exact ((cρ.comp continuous_fst).mul (cρ.comp continuous_snd)).mul ((continuous_const.mul hH).sub (hH.pow 2))
  have hd : ∫ x, φ x ∂μ = dep μ K m := rfl
  calc _ ≤ ∫ x, (φ x + margD μ K m x * dep μ K m) ∂μ := by
        refine integral_mono (cint μ (cont_inner μ hF)) (cint μ (hφc.add (cρ.mul continuous_const))) fun x => ?_
        show ∫ y, _ ∂μ ≤ _
        calc _ ≤ ∫ y, (margD μ K m y * φ x + margD μ K m x * φ y) ∂μ :=
              integral_mono (cint μ (hF.comp (continuous_const.prodMk continuous_id))) (cint μ ((cρ.mul continuous_const).add (continuous_const.mul hφc))) fun y => hpt x y
          _ = _ := by
              rw [integral_add ((cint μ cρ).mul_const _) ((cint μ hφc).const_mul _), integral_mul_const, integral_const_mul, margD_int μ hK0, one_mul, hd]
    _ = _ := by rw [integral_add (cint μ hφc) ((cint μ cρ).mul_const _), integral_mul_const, margD_int μ hK0, hd]; ring

end Kernel

/-! ### The gap of one operator from the purity at one period -/

section Ratio

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {K : C(X × X, ℝ)}

/-- **A purity above one half at one period leaves one state on top.** -/
theorem ratio_of_purity (hK : ∀ x y, K (x, y) = K (y, x)) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) {n : ℕ} (hn : 2 ≤ n) {u r : ℝ} (hZ : 0 < trZ μ K n)
    (hu : u < 1 / 2) (h : 1 - trZ μ K (2 * n) / trZ μ K n ^ 2 ≤ u) (hr : 0 ≤ r) (hrn : r ^ n = u / (1 - u)) : HasRatio (kerOp μ K) r := by
  obtain ⟨ι, -, e, ls, he, hs⟩ := hasSum_eigenvalues μ hK
  have hnn : ∀ i, 0 ≤ ls i := fun i => by
    have h := hpos (e i)
    rw [he i, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  have hs' : ∀ k, 2 ≤ k → HasSum (fun i => ls i ^ k) (trZ μ K k) := fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [trZ_eq_cyclic]; exact hs j
  obtain ⟨i₀, h0, htop⟩ := exists_top hnn (by omega) (hs' n hn) (hs' (2 * n) (by omega)) hZ hu (by linarith)
  refine hasRatio_of_eigenbasis e (kerOp_symm μ hK) he hnn h0 hr fun i hi => ?_
  refine le_of_pow_le_pow_left₀ (n := n) (by omega) (mul_nonneg hr h0.le) ?_
  rw [mul_pow, hrn]
  exact htop i hi

end Ratio

end RH.OwnTorus

end
