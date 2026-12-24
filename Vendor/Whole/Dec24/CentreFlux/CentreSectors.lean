import Vendor.Whole.Dec24.CentreFlux.GaussVacuum
import Vendor.Whole.Dec23.OneBox.FluxThree
import Vendor.Whole.Dec23.CubeGlue.Colour

/-!
# The centre of `SU(N)` and the electric flux of a box

* **`central_sq_eq_one`**: for `N` odd, a central `z ∈ SU(N)` with `z² = 1` is `1` (from Schur's lemma
  `RH.ColourGlue.quark_irr`). So for odd `N` the flux sector of `RH.OneBox.boxTwist` is empty: `fluxZ_odd`,
  `fluxFrac_odd`, `noFluxDefect_odd`, and in three directions `fluxFrac3_odd`, `noFlux3Defect_odd`.
* `TwistN μ K n`: a measure-preserving symmetry `κ` of the kernel with `κ^n = id`. `neutral m` is the trace of `T^m` on
  the functions fixed by `κ`, the trace of the kernel `n⁻¹ ∑_j K(x, κ^j y)` (`trZ_nker`). **`spectral_neutral`**: it is a
  sum of powers of eigenvalues `≥ 0`. **`double_le`**: `trZ (2m) ≤ neutral m · trZ m`; the top eigenvector of `T` is fixed
  by `κ` (`RH.CentreFlux.compOp_top`), so its eigenvalue is one of the neutral sector.
* `centreFlip N`: `e^{2πi/N}` (`RH.ColourGlue.centre N`) on the links in the first direction that start on the plane
  `x₁ = 0`; `boxTwistN`: the `Z_N` twist of the transfer kernel of a box slice; `neutralZ`: the box partition function on
  the states with `N`-ality-neutral electric flux through the plane.
* **`chargedFrac_le_boxDefect`**: `1 - neutralZ / boxZ ≤ boxDefect N β L₀` for every `SU(N)`.

Why it is here: `RH.OneBox.SmallBox N β` is the one input of `UniformGap N β`, and its confinement half was stated with a
`Z₂` twist that exists only for even `N`. The `Z_N` twist through `RH.ColourGlue.centre` gives the electric flux modulo
`N` (triality for `SU(3)`) and bounds the box defect below by its charged weight for every `N`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace RH.CentreFlux

open MeasureTheory Filter Topology StatementsV3 RH.TransferOperator RH.OneBox

/-! ## Odd `N` -/

/-- **For `N` odd, a central element of `SU(N)` with `z² = 1` is `1`.** -/
theorem central_sq_eq_one {N : ℕ} [NeZero N] (hN : Odd N) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) :
    z = 1 := by
  obtain ⟨c, hc⟩ := RH.ColourGlue.quark_irr (z : Matrix (Fin N) (Fin N) ℂ) fun U => (congrArg Subtype.val (hz U)).symm
  have hdet : (z : Matrix (Fin N) (Fin N) ℂ).det = 1 := (Matrix.mem_specialUnitaryGroup_iff.1 z.2).2
  rw [hc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at hdet
  have hsq : c * c = 1 := by
    have h' : (z : Matrix (Fin N) (Fin N) ℂ) * z = 1 := congrArg Subtype.val hz2
    rw [hc, Matrix.smul_mul, Matrix.one_mul, smul_smul] at h'
    have := congrFun (congrFun h' ⟨0, NeZero.pos N⟩) ⟨0, NeZero.pos N⟩
    simpa using this
  obtain ⟨k, rfl⟩ := hN
  have hc1 : c = 1 := by
    rw [pow_succ, pow_mul, sq, hsq, one_pow, one_mul] at hdet
    exact hdet
  apply Subtype.ext
  rw [hc, hc1, one_smul]
  rfl

theorem twistLinks_of_one {N : ℕ} {S : Type} {c : S → Fin 3 → SUN N} (h : ∀ q k, c q k = 1) (U : Links N S) :
    twistLinks c U = U := by
  funext q k
  show c q k * U q k = U q k
  rw [h, one_mul]

theorem flip_one {N : ℕ} (a b c : ℕ) (q : Fin a × Fin b × Fin c) (k : Fin 3) :
    RH.OneBox.flip (1 : SUN N) a b c q k = 1 := by
  unfold RH.OneBox.flip; split_ifs <;> rfl

theorem flipAt_one {N : ℕ} (a b c : ℕ) (d : Fin 3) (q : Fin a × Fin b × Fin c) (k : Fin 3) :
    flipAt (1 : SUN N) a b c d q k = 1 := by
  unfold flipAt; split_ifs <;> rfl

/-- **For `N` odd the partition function of the odd flux sector of a box is zero.** -/
theorem fluxZ_odd {N : ℕ} [NeZero N] (hN : Odd N) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ)
    (n a b c : ℕ) : fluxZ N hz hz2 β n a b c = 0 := by
  obtain rfl := central_sq_eq_one hN hz hz2
  have hκ : ∀ U, (boxTwist N hz hz2 β a b c).κ U = U := fun U => by
    show twistLinks (RH.OneBox.flip 1 a b c) U = U
    exact twistLinks_of_one (flip_one a b c) U
  unfold fluxZ
  rw [Twist.sec_eq _ (by norm_num)]
  have htw : (boxTwist N hz hz2 β a b c).tw n =
      trZ (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β) n := by
    unfold Twist.tw trZ
    simp only [hκ]
  rw [htw]
  ring

theorem noFluxZ_odd {N : ℕ} [NeZero N] (hN : Odd N) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1) (β : ℝ)
    (n a b c : ℕ) [NeZero n] : noFluxZ N hz hz2 β n a b c = boxZ N β n a b c := by
  rw [boxZ_eq_sec N hz hz2, fluxZ_odd hN hz hz2, add_zero]

/-- **For `N` odd the weight of the `Z₂` flux is zero.** -/
theorem fluxFrac_odd {N : ℕ} [NeZero N] (hN : Odd N) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1)
    (β : ℝ) (L₀ : ℕ) : fluxFrac N hz hz2 β L₀ = 0 := by
  unfold fluxFrac
  rw [fluxZ_odd hN hz hz2, zero_div]

/-- **For `N` odd the sector with no `Z₂` flux is the whole box.** -/
theorem noFluxDefect_odd {N : ℕ} [NeZero N] (hN : Odd N) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1)
    (β : ℝ) {L₀ : ℕ} (hL₀ : 1 ≤ L₀) : noFluxDefect N hz hz2 β L₀ = boxDefect N β L₀ := by
  have : NeZero L₀ := ⟨by omega⟩
  have : NeZero (2 * L₀) := ⟨by omega⟩
  unfold noFluxDefect boxDefect
  rw [noFluxZ_odd hN hz hz2, noFluxZ_odd hN hz hz2]

section three

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {K : C(X × X, ℝ)}

theorem twAt_of_id {g : X → X} (hg : ∀ x, g x = x) (n : ℕ) : twAt μ K g n = trZ μ K n := by
  unfold twAt trZ
  simp only [hg]

end three

theorem noFlux3Z_odd {N : ℕ} [NeZero N] (hN : Odd N) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1)
    (β : ℝ) (n a b c : ℕ) [NeZero n] : noFlux3Z N hz hz2 β n a b c = boxZ N β n a b c := by
  obtain rfl := central_sq_eq_one hN hz hz2
  have h1 : ∀ U, (boxTwist3 N hz hz2 β a b c).t₁.κ U = U := fun U => by
    show twistLinks (RH.OneBox.flip 1 a b c) U = U
    exact twistLinks_of_one (flip_one a b c) U
  have h2 : ∀ U, (boxTwist3 N hz hz2 β a b c).t₂.κ U = U := fun U => by
    show twistLinks (flipAt 1 a b c 1) U = U
    exact twistLinks_of_one (flipAt_one a b c 1) U
  have h3 : ∀ U, (boxTwist3 N hz hz2 β a b c).t₃.κ U = U := fun U => by
    show twistLinks (flipAt 1 a b c 2) U = U
    exact twistLinks_of_one (flipAt_one a b c 2) U
  unfold noFlux3Z
  rw [boxZ_eq_trZ, Twist3.leafB, Twist3.leaf_eq _ (Twist3.sgn_sq _) (Twist3.sgn_sq _) (Twist3.sgn_sq _)]
  rw [twAt_of_id (g := id) (fun x => rfl), twAt_of_id h1, twAt_of_id h2, twAt_of_id (fun x => by simp only [Function.comp_apply, h1, h2]),
    twAt_of_id h3, twAt_of_id (fun x => by simp only [Function.comp_apply, h1, h3]),
    twAt_of_id (fun x => by simp only [Function.comp_apply, h2, h3]),
    twAt_of_id (fun x => by simp only [Function.comp_apply, h1, h2, h3])]
  simp only [Twist3.sgn, if_true]
  ring

/-- **For `N` odd the weight of the flux in some direction is zero.** -/
theorem fluxFrac3_odd {N : ℕ} [NeZero N] (hN : Odd N) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1)
    (β : ℝ) {L₀ : ℕ} (hL₀ : 1 ≤ L₀) : fluxFrac3 N hz hz2 β L₀ = 0 := by
  have : NeZero L₀ := ⟨by omega⟩
  have h3 : 0 < boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  unfold fluxFrac3
  rw [noFlux3Z_odd hN hz hz2, div_self h3.ne', sub_self]

theorem noFlux3Defect_odd {N : ℕ} [NeZero N] (hN : Odd N) {z : SUN N} (hz : ∀ g, z * g = g * z) (hz2 : z * z = 1)
    (β : ℝ) {L₀ : ℕ} (hL₀ : 1 ≤ L₀) : noFlux3Defect N hz hz2 β L₀ = boxDefect N β L₀ := by
  have : NeZero L₀ := ⟨by omega⟩
  have : NeZero (2 * L₀) := ⟨by omega⟩
  unfold noFlux3Defect boxDefect
  rw [noFlux3Z_odd hN hz hz2, noFlux3Z_odd hN hz hz2]

/-! ## Sums over a period -/

theorem sum_range_shift {M : Type*} [AddCommGroup M] {n : ℕ} (g : ℕ → M) (hg : g n = g 0) :
    ∑ j ∈ Finset.range n, g (j + 1) = ∑ j ∈ Finset.range n, g j := by
  have h1 := Finset.sum_range_succ' g n
  have h2 := Finset.sum_range_succ g n
  rw [hg] at h2
  exact add_right_cancel (h1.symm.trans h2)

theorem sum_range_add {M : Type*} [AddCommGroup M] {n : ℕ} (g : ℕ → M) (hg : ∀ j, g (j + n) = g j) (a : ℕ) :
    ∑ j ∈ Finset.range n, g (j + a) = ∑ j ∈ Finset.range n, g j := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have e : ∀ j, j + (a + 1) = j + 1 + a := fun j => by omega
    simp only [e]
    have h : (fun j => g (j + a)) n = (fun j => g (j + a)) 0 := by
      simp only [zero_add]; rw [add_comm]; exact hg a
    exact (sum_range_shift (fun j => g (j + a)) h).trans ih

theorem sum_range_sub {M : Type*} [AddCommGroup M] {n : ℕ} (g : ℕ → M) (hg : g n = g 0) :
    ∑ j ∈ Finset.range n, g (n - j) = ∑ j ∈ Finset.range n, g j := by
  have h1 : ∑ j ∈ Finset.range n, g (n - j) = ∑ j ∈ Finset.range n, g (n - 1 - j + 1) :=
    Finset.sum_congr rfl fun j hj => by rw [Finset.mem_range] at hj; congr 1; omega
  rw [h1]
  exact (Finset.sum_range_reflect (fun j => g (j + 1)) n).trans (sum_range_shift g hg)

/-! ## A symmetry of finite order -/

section twistN

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- A measure-preserving symmetry of the kernel whose `n`-th power is the identity. -/
structure TwistN (μ : Measure X) (K : C(X × X, ℝ)) (n : ℕ) where
  κ : X ≃ᵐ X
  cont : Continuous κ
  order : ∀ x, (⇑κ)^[n] x = x
  mp : MeasurePreserving κ μ μ
  inv : ∀ x y, K (κ x, κ y) = K (x, y)

namespace TwistN

variable {K : C(X × X, ℝ)} {n : ℕ} (τ : TwistN μ K n)

/-- The trace of `T^m` on the functions fixed by `κ`. -/
noncomputable def neutral (m : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, ∫ x, iter μ K (m - 1) (x, (⇑τ.κ)^[j] x) ∂μ

theorem iterate_succ'' (j : ℕ) (x : X) : (⇑τ.κ)^[j + 1] x = τ.κ ((⇑τ.κ)^[j] x) :=
  Function.iterate_succ_apply' _ _ _

theorem iterate_cont (j : ℕ) : Continuous (⇑τ.κ)^[j] := τ.cont.iterate j

theorem iterate_period (j : ℕ) (x : X) : (⇑τ.κ)^[j + n] x = (⇑τ.κ)^[j] x := by
  rw [Function.iterate_add_apply, τ.order]

theorem iterate_sub (j : ℕ) (hj : j ≤ n) (x : X) : (⇑τ.κ)^[n - j] ((⇑τ.κ)^[j] x) = x := by
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj, τ.order]

theorem iterate_sub' (j : ℕ) (hj : j ≤ n) (x : X) : (⇑τ.κ)^[j] ((⇑τ.κ)^[n - j] x) = x := by
  rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hj, τ.order]

theorem inv_iterate (j : ℕ) (x y : X) : K ((⇑τ.κ)^[j] x, (⇑τ.κ)^[j] y) = K (x, y) := by
  induction j generalizing x y with
  | zero => rfl
  | succ j ih => rw [τ.iterate_succ'', τ.iterate_succ'', τ.inv, ih]

theorem integral_iterate (g : X → ℝ) (j : ℕ) : ∫ x, g ((⇑τ.κ)^[j] x) ∂μ = ∫ x, g x ∂μ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [Function.iterate_succ_apply]
    exact (τ.mp.integral_comp' (f := τ.κ) fun x => g ((⇑τ.κ)^[j] x)).trans ih

theorem iter_κ (m : ℕ) (x y : X) : iter μ K m (τ.κ x, τ.κ y) = iter μ K m (x, y) := by
  induction m generalizing x y with
  | zero => exact τ.inv x y
  | succ m ih =>
    show ∫ z, K (τ.κ x, z) * iter μ K m (z, τ.κ y) ∂μ = ∫ z, K (x, z) * iter μ K m (z, y) ∂μ
    rw [← τ.mp.integral_comp' (f := τ.κ) fun z => K (τ.κ x, z) * iter μ K m (z, τ.κ y)]
    simp only [τ.inv, ih]

/-- The kernel of `T` on the functions fixed by `κ`: `n⁻¹ ∑_{j < n} K(x, κ^j y)`. -/
noncomputable def nker : C(X × X, ℝ) :=
  ⟨fun p => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, K (p.1, (⇑τ.κ)^[j] p.2),
    continuous_const.mul (continuous_finsetSum _ fun j _ =>
      K.continuous.comp (continuous_fst.prodMk ((τ.iterate_cont j).comp continuous_snd)))⟩

theorem nker_apply (x y : X) : τ.nker (x, y) = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, K (x, (⇑τ.κ)^[j] y) := rfl

theorem nker_symm (hK : ∀ x y, K (x, y) = K (y, x)) (x y : X) : τ.nker (x, y) = τ.nker (y, x) := by
  rw [nker_apply, nker_apply]
  congr 1
  have e : ∀ j ∈ Finset.range n, K (y, (⇑τ.κ)^[j] x) = K (x, (⇑τ.κ)^[n - j] y) := fun j hj => by
    rw [Finset.mem_range] at hj
    rw [hK y ((⇑τ.κ)^[j] x), ← τ.inv_iterate (n - j) ((⇑τ.κ)^[j] x) y, τ.iterate_sub j hj.le]
  rw [Finset.sum_congr rfl e]
  exact (sum_range_sub (fun j => K (x, (⇑τ.κ)^[j] y)) (by simp only [τ.order, Function.iterate_zero, id_eq])).symm

/-- Integrating against the neutral kernel does not see a `κ`-invariant function's twist. -/
theorem integral_nker_mul (hn : 0 < n) {g : X → ℝ} (hgc : Continuous g) (hg : ∀ z, g (τ.κ z) = g z) (x : X) :
    ∫ z, τ.nker (x, z) * g z ∂μ = ∫ z, K (x, z) * g z ∂μ := by
  have hgj : ∀ j z, g ((⇑τ.κ)^[j] z) = g z := fun j => by
    induction j with
    | zero => exact fun z => rfl
    | succ j ih => exact fun z => by rw [τ.iterate_succ'', hg, ih]
  have hc : ∀ j, Continuous fun z => K (x, (⇑τ.κ)^[j] z) * g z := fun j =>
    (K.continuous.comp (continuous_const.prodMk (τ.iterate_cont j))).mul hgc
  have e1 : ∀ z, τ.nker (x, z) * g z = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, K (x, (⇑τ.κ)^[j] z) * g z := fun z => by
    rw [nker_apply, mul_assoc, Finset.sum_mul]
  simp only [e1]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => cint μ (hc j)]
  have e2 : ∀ j, ∫ z, K (x, (⇑τ.κ)^[j] z) * g z ∂μ = ∫ z, K (x, z) * g z ∂μ := fun j => by
    have h := τ.integral_iterate (fun z => K (x, z) * g z) j
    simp only [hgj] at h
    exact h
  simp only [e2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem iter_nker (hn : 0 < n) (m : ℕ) (x y : X) :
    iter μ τ.nker m (x, y) = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, iter μ K m (x, (⇑τ.κ)^[j] y) := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    have hGc : Continuous fun z => ∑ l ∈ Finset.range n, iter μ K m (z, (⇑τ.κ)^[l] y) :=
      continuous_finsetSum _ fun l _ => (iter μ K m).continuous.comp (Continuous.prodMk_left _)
    have hG : ∀ z, (∑ l ∈ Finset.range n, iter μ K m (τ.κ z, (⇑τ.κ)^[l] y)) =
        ∑ l ∈ Finset.range n, iter μ K m (z, (⇑τ.κ)^[l] y) := fun z => by
      have e : ∀ l, iter μ K m (z, (⇑τ.κ)^[l] y) = iter μ K m (τ.κ z, (⇑τ.κ)^[l + 1] y) := fun l => by
        rw [τ.iterate_succ'', τ.iter_κ]
      simp only [e]
      exact (sum_range_shift (fun l => iter μ K m (τ.κ z, (⇑τ.κ)^[l] y))
        (by simp only [τ.order, Function.iterate_zero, id_eq])).symm
    show ∫ z, τ.nker (x, z) * iter μ τ.nker m (z, y) ∂μ =
      (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ z, K (x, z) * iter μ K m (z, (⇑τ.κ)^[j] y) ∂μ
    have e1 : ∀ z, τ.nker (x, z) * iter μ τ.nker m (z, y) =
        (n : ℝ)⁻¹ * (τ.nker (x, z) * ∑ l ∈ Finset.range n, iter μ K m (z, (⇑τ.κ)^[l] y)) := fun z => by
      rw [ih]; ring
    simp only [e1]
    rw [integral_const_mul, τ.integral_nker_mul hn hGc hG x]
    congr 1
    simp only [Finset.mul_sum]
    exact integral_finsetSum _ fun l _ => cint μ ((K.continuous.comp (Continuous.prodMk_right x)).mul
      ((iter μ K m).continuous.comp (Continuous.prodMk_left _)))

theorem trZ_nker (hn : 0 < n) (m : ℕ) : trZ μ τ.nker m = τ.neutral m := by
  unfold trZ neutral
  simp only [τ.iter_nker hn]
  rw [integral_const_mul, integral_finsetSum _ fun j _ => cint μ (f := fun x => iter μ K (m - 1) (x, (⇑τ.κ)^[j] x))
    ((iter μ K (m - 1)).continuous.comp (continuous_id.prodMk (τ.iterate_cont j)))]
  rw [Fin.sum_univ_eq_sum_range (fun j => ∫ x, iter μ K (m - 1) (x, (⇑τ.κ)^[j] x) ∂μ) n]

/-! ### The operator -/

/-- `f ↦ f ∘ κ` on `L²`. -/
noncomputable def J : L2 μ →L[ℝ] L2 μ := compOp τ.κ τ.mp

theorem J_pow_ae (j : ℕ) (f : L2 μ) : ((τ.J ^ j) f : X → ℝ) =ᵐ[μ] fun x => f ((⇑τ.κ)^[j] x) := by
  induction j with
  | zero =>
    rw [pow_zero, one_apply_eq_self]
    exact Filter.EventuallyEq.rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp]
    filter_upwards [compOp_ae τ.κ τ.mp ((τ.J ^ j) f), comp_ae τ.κ τ.mp ih] with x h1 h2
    show (compOp τ.κ τ.mp ((τ.J ^ j) f)) x = _
    rw [h1, h2, Function.iterate_succ_apply]

theorem J_pow_n : τ.J ^ n = 1 := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [one_apply_eq_self]
  apply Lp.ext
  filter_upwards [τ.J_pow_ae n f] with x hx
  rw [hx, τ.order]

theorem J_pow_period (j : ℕ) : τ.J ^ (j + n) = τ.J ^ j := by rw [pow_add, τ.J_pow_n, mul_one]

theorem inner_J_pow (j : ℕ) (f g : L2 μ) : inner ℝ ((τ.J ^ j) f) ((τ.J ^ j) g) = inner ℝ f g := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp]
    exact (inner_compOp τ.κ τ.mp _ _).trans ih

theorem J_comm : τ.J * kerOp μ K = kerOp μ K * τ.J :=
  ContinuousLinearMap.ext fun f => compOp_kerOp τ.κ τ.mp τ.inv f

/-- The projection onto the functions fixed by `κ`: `n⁻¹ ∑_{j < n} J^j`. -/
noncomputable def proj : L2 μ →L[ℝ] L2 μ := (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, τ.J ^ j

theorem proj_apply (f : L2 μ) : τ.proj f = (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, (τ.J ^ j) f := by
  rw [proj, _root_.smul_apply, _root_.sum_apply]

theorem J_pow_mul_sum (a : ℕ) : τ.J ^ a * ∑ j ∈ Finset.range n, τ.J ^ j = ∑ j ∈ Finset.range n, τ.J ^ j := by
  rw [Finset.mul_sum]
  simp only [← pow_add]
  have h := sum_range_add (fun j => τ.J ^ j) τ.J_pow_period a
  rw [← h]
  exact Finset.sum_congr rfl fun j _ => by rw [add_comm]

theorem proj_mul_proj (hn : 0 < n) : τ.proj * τ.proj = τ.proj := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold proj
  rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul]
  simp only [τ.J_pow_mul_sum]
  rw [Finset.sum_const, Finset.card_range, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  field_simp

theorem proj_comm : τ.proj * kerOp μ K = kerOp μ K * τ.proj := by
  have h : Commute τ.proj (kerOp μ K) := by
    unfold proj
    refine Commute.smul_left (Commute.sum_left _ _ _ fun j _ => ?_) _
    exact Commute.pow_left (τ.J_comm : Commute τ.J (kerOp μ K)) j
  exact h.eq

theorem inner_proj (f g : L2 μ) : inner ℝ (τ.proj f) g = inner ℝ f (τ.proj g) := by
  rw [τ.proj_apply, τ.proj_apply, real_inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  congr 1
  have e : ∀ j ∈ Finset.range n, inner ℝ ((τ.J ^ j) f) g = inner ℝ f ((τ.J ^ (n - j)) g) := fun j hj => by
    rw [Finset.mem_range] at hj
    have h1 : g = (τ.J ^ j) ((τ.J ^ (n - j)) g) := by
      rw [← mul_apply_eq_comp, ← pow_add, Nat.add_sub_cancel' hj.le, τ.J_pow_n,
        one_apply_eq_self]
    conv_lhs => rw [h1]
    exact τ.inner_J_pow j f _
  rw [Finset.sum_congr rfl e]
  exact sum_range_sub (fun j => inner ℝ f ((τ.J ^ j) g)) (by simp only [τ.J_pow_n, pow_zero])

/-- **The operator of the neutral kernel is `T` times the projection.** -/
theorem kerOp_nker : kerOp μ τ.nker = kerOp μ K * τ.proj := by
  refine ContinuousLinearMap.ext fun f => ?_
  rw [mul_apply_eq_comp]
  apply Lp.ext
  have hJ : ∀ᵐ y ∂μ, ∀ j : ℕ, ((τ.J ^ j) f) y = f ((⇑τ.κ)^[j] y) := ae_all_iff.2 fun j => τ.J_pow_ae j f
  have hP : (τ.proj f : X → ℝ) =ᵐ[μ] fun y => (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, f ((⇑τ.κ)^[j] y) := by
    rw [τ.proj_apply]
    filter_upwards [Lp.coeFn_smul (n : ℝ)⁻¹ (∑ j ∈ Finset.range n, (τ.J ^ j) f),
      Lp.coeFn_fun_finsetSum (Finset.range n) fun j => (τ.J ^ j) f, hJ] with y h1 h2 h3
    rw [h1, Pi.smul_apply, h2, smul_eq_mul]
    simp only [h3]
  filter_upwards [kerOp_ae μ τ.nker f, kerOp_ae μ K (τ.proj f)] with x h1 h2
  rw [h1, h2]
  have hi : ∀ j, Integrable (fun y => f ((⇑τ.κ)^[j] y)) μ := fun j =>
    (integrable_L2 μ ((τ.J ^ j) f)).congr (τ.J_pow_ae j f)
  have hb : ∀ j, Integrable (fun y => K (x, y) * f ((⇑τ.κ)^[j] y)) μ := fun j =>
    (hi j).bdd_mul (c := ‖K‖) (K.continuous.comp (Continuous.prodMk_right x)).aestronglyMeasurable
      (Eventually.of_forall fun _ => K.norm_coe_le_norm _)
  have hb' : ∀ j, Integrable (fun y => K (x, (⇑τ.κ)^[j] y) * f y) μ := fun j =>
    (integrable_L2 μ f).bdd_mul (c := ‖K‖)
      (K.continuous.comp (continuous_const.prodMk (τ.iterate_cont j))).aestronglyMeasurable
      (Eventually.of_forall fun _ => K.norm_coe_le_norm _)
  -- the right side
  have hR : ∫ y, K (x, y) * τ.proj f y ∂μ = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ y, K (x, y) * f ((⇑τ.κ)^[j] y) ∂μ := by
    rw [integral_congr_ae (hP.mono fun y hy => by rw [hy]), ← integral_finsetSum _ fun j _ => hb j,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  -- the left side
  have hL : ∫ y, τ.nker (x, y) * f y ∂μ = (n : ℝ)⁻¹ * ∑ j ∈ Finset.range n, ∫ y, K (x, (⇑τ.κ)^[j] y) * f y ∂μ := by
    rw [← integral_finsetSum _ fun j _ => hb' j, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [nker_apply, mul_assoc, Finset.sum_mul]
  rw [hR, hL]
  congr 1
  have e : ∀ j ∈ Finset.range n, ∫ y, K (x, (⇑τ.κ)^[j] y) * f y ∂μ =
      ∫ y, K (x, y) * f ((⇑τ.κ)^[n - j] y) ∂μ := fun j hj => by
    rw [Finset.mem_range] at hj
    rw [← τ.integral_iterate (fun y => K (x, (⇑τ.κ)^[j] y) * f y) (n - j)]
    simp only [τ.iterate_sub' j hj.le]
  rw [Finset.sum_congr rfl e]
  exact sum_range_sub (fun j => ∫ y, K (x, y) * f ((⇑τ.κ)^[j] y) ∂μ)
    (by simp only [τ.order, Function.iterate_zero, id_eq])

/-- **The neutral sector operator is positive.** -/
theorem nker_nonneg (hn : 0 < n) (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) (f : L2 μ) :
    0 ≤ inner ℝ f (kerOp μ τ.nker f) := by
  have h1 : kerOp μ τ.nker f = τ.proj (kerOp μ K (τ.proj f)) := by
    rw [τ.kerOp_nker, mul_apply_eq_comp]
    have e := congrArg (fun A : L2 μ →L[ℝ] L2 μ => A f) (τ.proj_mul_proj hn)
    have e2 := congrArg (fun A : L2 μ →L[ℝ] L2 μ => A (τ.proj f)) τ.proj_comm
    simp only [mul_apply_eq_comp] at e e2
    rw [e2, e]
  rw [h1, ← τ.inner_proj]
  exact hpos _

/-- **The neutral sector is a sum of powers of eigenvalues `≥ 0`.** -/
theorem spectral_neutral (hn : 0 < n) (hK : ∀ x y, K (x, y) = K (y, x))
    (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) : Spectral fun m => τ.neutral m := by
  obtain ⟨ι, -, e, lam, he, hsum⟩ := hasSum_eigenvalues μ (K := τ.nker) (τ.nker_symm hK)
  refine ⟨ι, lam, fun i => ?_, fun m hm => ?_⟩
  · have h := τ.nker_nonneg hn hpos (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    show HasSum _ (τ.neutral (k + 2))
    rw [← τ.trZ_nker hn, trZ_eq_cyclic]
    exact hsum k

/-- **Doubling the period is bounded by the neutral sector**: `trZ (2m) ≤ neutral m · trZ m`. -/
theorem double_le (hn : 0 < n) (hK : ∀ x y, K (x, y) = K (y, x))
    (hpos : ∀ f : L2 μ, 0 ≤ inner ℝ f (kerOp μ K f)) (hKpos : ∀ p, 0 < K p) {m : ℕ} (hm : 2 ≤ m) :
    trZ μ K (2 * m) ≤ τ.neutral m * trZ μ K m := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMinOn (Set.univ_nonempty (α := X × X)) K.continuous.continuousOn
  obtain ⟨r, -, hr1, lam, Ω, hl, hΩ1, hΩ, hf⟩ := exists_hasRatio μ hK (hKpos p) (fun q => hp (Set.mem_univ q)) hpos
  have hsymm := kerOp_symm μ hK
  have hle := norm_le_of_ratio hsymm hl hr1.le hΩ1 hΩ hf
  -- the top eigenvector is fixed by the twist, so it lies in the neutral sector
  have hfix : τ.J Ω = Ω := compOp_top hKpos τ.κ τ.mp τ.inv hl hr1 hΩ1 hΩ hf hsymm
  have hfixj : ∀ j, (τ.J ^ j) Ω = Ω := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', mul_apply_eq_comp, ih, hfix]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hproj : τ.proj Ω = Ω := by
    rw [τ.proj_apply]
    simp only [hfixj, Finset.sum_const, Finset.card_range]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hn', one_smul]
  have hPΩ : kerOp μ τ.nker Ω = lam • Ω := by rw [τ.kerOp_nker, mul_apply_eq_comp, hproj, hΩ]
  -- `λ^m ≤ neutral m`
  have h1 : lam ^ m ≤ τ.neutral m := by
    obtain ⟨ι, -, e, ms, he, hs⟩ := hasSum_eigenvalues μ (K := τ.nker) (τ.nker_symm hK)
    have hnn : ∀ i, 0 ≤ ms i := fun i => by
      have h := τ.nker_nonneg hn hpos (e i)
      rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
      simpa using h
    obtain ⟨i, hi⟩ : ∃ i, inner ℝ (e i) Ω ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have h := e.hasSum_inner_mul_inner Ω Ω
      have h0 : (fun i => inner ℝ Ω (e i) * inner ℝ (e i) Ω) = fun _ => (0 : ℝ) :=
        funext fun i => by rw [hcon i, mul_zero]
      rw [h0, real_inner_self_eq_norm_sq, hΩ1] at h
      have := h.unique hasSum_zero
      norm_num at this
    have hμ : ms i = lam := by
      have e1 : inner ℝ (kerOp μ τ.nker (e i)) Ω = inner ℝ (e i) (kerOp μ τ.nker Ω) :=
        kerOp_symm μ (τ.nker_symm hK) (e i) Ω
      rw [he, hPΩ, real_inner_smul_left, inner_smul_right] at e1
      exact mul_right_cancel₀ hi e1
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hs' := hs k
    rw [← trZ_eq_cyclic, τ.trZ_nker hn] at hs'
    rw [← hμ]
    exact le_hasSum hs' i fun j _ => pow_nonneg (hnn j) _
  -- `trZ (2m) ≤ λ^m trZ m`
  obtain ⟨ι, -, e, ls, he, hs⟩ := hasSum_eigenvalues μ hK
  have hnn : ∀ i, 0 ≤ ls i := fun i => by
    have h := hpos (e i)
    rw [he, inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i] at h
    simpa using h
  have hlei : ∀ i, ls i ≤ lam := fun i => by
    have h := hle (e i)
    rw [he, norm_smul, e.orthonormal.1 i, mul_one, mul_one, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans h
  have hz : ∀ k, 2 ≤ k → HasSum (fun i => ls i ^ k) (trZ μ K k) := fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [trZ_eq_cyclic]
    exact hs j
  have h2 : trZ μ K (2 * m) ≤ lam ^ m * trZ μ K m := by
    refine hasSum_le (fun i => ?_) (hz (2 * m) (by omega)) ((hz m hm).mul_left (lam ^ m))
    rw [two_mul, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hnn i) (hlei i) m) (pow_nonneg (hnn i) m)
  have h3 : 0 ≤ trZ μ K m := (hz m hm).nonneg fun i => pow_nonneg (hnn i) m
  nlinarith [mul_le_mul_of_nonneg_right h1 h3]

end TwistN

end twistN

/-! ## The `Z_N` twist of a box -/

section sites

variable {N : ℕ} {S : Type} {sh : Fin 3 → S → S} {c : S → Fin 3 → SUN N}

theorem sPlaq_twist' (hcen : ∀ q k g, c q k * g = g * c q k) (hsh : ∀ p i j, j ≠ i → c (sh j p) i = c p i)
    (U : Links N S) (p : S) {i j : Fin 3} (hij : i ≠ j) :
    sPlaq sh (twistLinks c U) p i j = sPlaq sh U p i j := by
  unfold sPlaq twistLinks
  rw [hsh p i j (Ne.symm hij), ← hsh p j i hij]
  exact central_plaq (hcen p i) (hcen (sh i p) j) _ _ _ _

theorem tPlaq_twist' (hcen : ∀ q k g, c q k * g = g * c q k) (U : Links N S) (W : Rungs N S) (V : Links N S) (p : S)
    (i : Fin 3) : tPlaq sh (twistLinks c U) W (twistLinks c V) p i = c p i * tPlaq sh U W V p i * (c p i)⁻¹ := by
  unfold tPlaq twistLinks
  have h := hcen p i
  calc W p * (c p i * V p i) * (W (sh i p))⁻¹ * (c p i * U p i)⁻¹
      = (W p * c p i) * V p i * (W (sh i p))⁻¹ * (U p i)⁻¹ * (c p i)⁻¹ := by group
    _ = c p i * (W p * V p i * (W (sh i p))⁻¹ * (U p i)⁻¹) * (c p i)⁻¹ := by rw [← h (W p)]; group

variable [Fintype S]

/-- **A central twist that does not change along the other directions is a symmetry of the transfer kernel.** -/
theorem siteKernel_twist' (hcen : ∀ q k g, c q k * g = g * c q k) (hsh : ∀ p i j, j ≠ i → c (sh j p) i = c p i)
    (β : ℝ) (U V : Links N S) :
    siteKernel N sh β (twistLinks c U, twistLinks c V) = siteKernel N sh β (U, V) := by
  have hs : ∀ U : Links N S, sAct sh (twistLinks c U) = sAct sh U := fun U => by
    unfold sAct
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
    rw [sPlaq_twist' hcen hsh U p (ne_of_lt (Finset.mem_filter.1 hj).2)]
  have ht : ∀ W : Rungs N S, tAct sh (twistLinks c U) W (twistLinks c V) = tAct sh U W V := fun W => by
    unfold tAct
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun i _ => ?_
    rw [tPlaq_twist' hcen, plaq_conj]
  rw [siteKernel_apply, siteKernel_apply, hs, hs]
  unfold stepKernel
  simp only [ht]

/-- A twist by central factors as a measurable equivalence. -/
def twistEquivN (c : S → Fin 3 → SUN N) : Links N S ≃ᵐ Links N S where
  toFun := twistLinks c
  invFun := twistLinks fun q k => (c q k)⁻¹
  left_inv U := by funext q k; exact inv_mul_cancel_left (c q k) (U q k)
  right_inv U := by funext q k; exact mul_inv_cancel_left (c q k) (U q k)
  measurable_toFun := continuous_twistLinks.measurable
  measurable_invFun := continuous_twistLinks.measurable

theorem twistLinks_iterate (c : S → Fin 3 → SUN N) (j : ℕ) (U : Links N S) :
    (twistLinks c)^[j] U = fun q k => c q k ^ j * U q k := by
  induction j with
  | zero => funext q k; simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext q k
    show c q k * (c q k ^ j * U q k) = c q k ^ (j + 1) * U q k
    rw [pow_succ', mul_assoc]

end sites

/-- `e^{2πi/N}` on the links in the first direction that start on the plane `x₁ = 0`. -/
noncomputable def centreFlip (N : ℕ) [NeZero N] (a b c : ℕ) : Fin a × Fin b × Fin c → Fin 3 → SUN N :=
  fun q k => if k = 0 ∧ (q.1 : ℕ) = 0 then RH.ColourGlue.centre N else 1

theorem centreFlip_central (N : ℕ) [NeZero N] (a b c : ℕ) (q : Fin a × Fin b × Fin c) (k : Fin 3) (g : SUN N) :
    centreFlip N a b c q k * g = g * centreFlip N a b c q k := by
  unfold centreFlip
  split_ifs
  · exact RH.ColourGlue.centre_comm g
  · simp

theorem centreFlip_shift (N : ℕ) [NeZero N] (a b c : ℕ) (p : Fin a × Fin b × Fin c) (i j : Fin 3) (hji : j ≠ i) :
    centreFlip N a b c (sliceSh a b c j p) i = centreFlip N a b c p i := by
  unfold centreFlip
  by_cases hi : i = 0
  · subst hi
    rw [sliceSh_fst a b c hji]
  · simp [hi]

theorem centreFlip_pow (N : ℕ) [NeZero N] (a b c : ℕ) (q : Fin a × Fin b × Fin c) (k : Fin 3) :
    centreFlip N a b c q k ^ N = 1 := by
  unfold centreFlip
  split_ifs
  · exact RH.ColourGlue.centre_pow
  · exact one_pow N

/-- **The `Z_N` twist of the slice `a × b × c`**: multiplication by `e^{2πi/N}` on the links through the plane. -/
noncomputable def boxTwistN (N : ℕ) [NeZero N] (β : ℝ) (a b c : ℕ) :
    TwistN (linkHaar N (Fin a × Fin b × Fin c)) (siteKernel N (sliceSh a b c) β) N where
  κ := twistEquivN (centreFlip N a b c)
  cont := continuous_twistLinks
  order U := by
    show (twistLinks (centreFlip N a b c))^[N] U = U
    rw [twistLinks_iterate]
    funext q k
    rw [centreFlip_pow, one_mul]
  mp := measurePreserving_twistLinks
  inv := siteKernel_twist' (centreFlip_central N a b c) (centreFlip_shift N a b c) β

/-- The box partition function `m × a × b × c` restricted to the states with `N`-ality-neutral electric flux through
the plane. -/
noncomputable def neutralZ (N : ℕ) [NeZero N] (β : ℝ) (m a b c : ℕ) : ℝ := (boxTwistN N β a b c).neutral m

/-- **Doubling the period of a box is bounded by the neutral sector**, for every `SU(N)`. -/
theorem boxZ_double_le_neutral (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} (hm : 2 ≤ m) (a b c : ℕ) :
    boxZ N β (2 * m) a b c ≤ neutralZ N β m a b c * boxZ N β m a b c := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero (2 * m) := ⟨by omega⟩
  rw [boxZ_eq_trZ, boxZ_eq_trZ]
  exact (boxTwistN N β a b c).double_le (NeZero.pos N) (siteKernel_symm _ β) (siteKernel_nonneg _ hβ)
    (siteKernel_pos β) hm

theorem spectral_neutralZ (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 ≤ β) (a b c : ℕ) :
    Spectral fun m => neutralZ N β m a b c :=
  (boxTwistN N β a b c).spectral_neutral (NeZero.pos N) (siteKernel_symm _ β) (siteKernel_nonneg _ hβ)

/-- **The box defect is at least the weight of the charged electric flux**, for every `SU(N)`:
`1 - neutralZ / boxZ ≤ boxDefect N β L₀`. -/
theorem chargedFrac_le_boxDefect (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 ≤ β) {L₀ : ℕ} (hL₀ : 2 ≤ L₀) :
    1 - neutralZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ≤ boxDefect N β L₀ := by
  have h1 := boxZ_double_le_neutral N hβ hL₀ (2 * L₀) (2 * L₀) (2 * L₀)
  have h3 : 0 < boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := siteZ_pos _ β
  unfold boxDefect
  have h4 : boxZ N β (2 * L₀) (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) ^ 2 ≤
      neutralZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) / boxZ N β L₀ (2 * L₀) (2 * L₀) (2 * L₀) := by
    rw [div_le_div_iff₀ (by positivity) h3]
    nlinarith
  linarith

end RH.CentreFlux
