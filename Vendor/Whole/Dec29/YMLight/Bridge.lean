import Vendor.Whole.Dec29.YMLight.Steps

/-!
# The bridge: SameTable's box defect is PurityStep's for every plaquette weight (light layer)

Tom, 2026-12-29: "try all 3"; the third of them, "Bridge defB to defW: prove defB = defW for every weight, so PurityStep's box bound plugs
into WilsonStop".

The tree has two box defects for a plaquette weight `ω`. SameTable's `defB ω L₀` is built from the partition function of the periodic box
with `ω` on every plaquette (`boxW`, an integral over all links). PurityStep's `defW ω n` is built from traces of powers of the weighted transfer
kernel `kernelW ω` on the slice of side `2(n + 1)`. For Wilson's weight both are the tree's `boxDefect` (`defB_wilson`, `defW_wilson`, through
`boxZ_cube`). For other weights nothing joined them.

* **`prodW_cut`**: on `ℤ/n × S` the product of the plaquette weights is the product over time of the spatial weights of each slice and the
  weights of the plaquettes between consecutive slices. It is `act4_cut` with products of `ω` in place of sums of `plaq`.
* **`partW_time`**: so the partition function on `ℤ/n × S` is the cyclic integral of the weighted kernel `siteKernelW ω sh`. The spatial
  weights are split as `√w · √w` between the two steps next to a slice; this is `siteZ_time` for any weight.
* **`siteKernelW_cube`**: on the cubic slice that kernel is `kernelW ω L`. **`boxW_cube`**: `boxW ω n L L L = cyclic (kernelW ω L) n`.
* **`defB_eq_defW`**: **`defB ω (n + 1) = defW ω n` for every plaquette weight.**
* **`defB_le_of_infl`**: so PurityStep's strong-coupling bound holds for `defB`: a weight of influence `τ` with `τ(s + 1/s + 12) < 1` has
  `defB ω (n + 1) ≤ κ (n + 1)³/s^{n+1}`. **`eventually_defB_small`**: for `14τ < 1`, `defB ω L ≤ 1/100` at every large box.
* **`wilsonStop_of_infl`**: in the repaired descent the end input is discharged when the stopped weight has influence below `1/14`: from
  one side `L₁` on, `WilsonStop P j L` is `Purer` at the `j` steps alone. **`uniformGap_of_steps_infl`**: those steps give the gap at `P`.

**What it teaches.** The two forms of the step, SameTable's `Purer` (constant `1`, boxes doubled exactly) and ym_gap's `PurityStep` (any
constant, boxes enlarged), are about the same numbers. The end of the chain has two strong-coupling tools, the flat bound `1536 ε` and the
influence bound `κ n³/s^n`, and they apply to the same defect. With the influence bound the descent can stop where the weight first has
influence below `1/14` and enlarge its box, so the flat end `K ≤ 2⁻²¹` is no longer needed. What remains at the stop is the gap between
`1/14` and `1/4` (`Steps.lean`).

**What is not trivial and what is.** `prodW_cut`, `partW_time`, `boxW_cube` are the time-slicing of the weighted lattice. They are the tree's
Wilson proofs (`act4_cut`, `siteZ_time`, `boxZ_cube`) redone for any weight, with nothing new in the method. `defB_eq_defW` is the join. The
end-test theorems are `defW_le_of_infl` read through it, with PurityStep's choice `s = 2 − 14τ`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.YMLight

open MeasureTheory Filter Topology StatementsV3 RH.HurwitzGauge RH.TransferOperator RH.OneBox RH.WeakCoupling RH.SameTable

/-! ## The weighted transfer kernel of any slice -/

section slice

variable {S : Type} [Fintype S] (ω : PlaqWeight 2) (sh : Fin 3 → S → S)

/-- The weight of the spatial plaquettes of a slice. -/
def sWt (U : Links 2 S) : ℝ :=
  ∏ x : S, ∏ i : Fin 3, ∏ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), ω.w (sPlaq sh U x i j)

/-- Its square root, shared by the two steps next to the slice. -/
def sHalf (U : Links 2 S) : ℝ :=
  ∏ x : S, ∏ i : Fin 3, ∏ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), ω.v (sPlaq sh U x i j)

/-- The weight of the plaquettes between two slices. -/
def tWt (U : Links 2 S) (W : Rungs 2 S) (V : Links 2 S) : ℝ := ∏ x : S, ∏ i : Fin 3, ω.w (tPlaq sh U W V x i)

/-- One time step with the time links integrated out. -/
def stepW (U V : Links 2 S) : ℝ := ∫ W, tWt ω sh U W V ∂rungHaar 2 S

theorem sHalf_sq (U : Links 2 S) : sHalf ω sh U ^ 2 = sWt ω sh U := by
  unfold sHalf sWt
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun x _ => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  exact Real.sq_sqrt (ω.w_pos _).le

theorem continuous_sHalf : Continuous (sHalf ω sh) := by
  unfold sHalf sPlaq
  refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  exact ω.cont_v.comp (by fun_prop)

theorem continuous_sWt : Continuous (sWt ω sh) := by
  unfold sWt sPlaq
  refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  exact ω.cont.comp (by fun_prop)

theorem continuous_tWt : Continuous fun p : (Links 2 S × Links 2 S) × Rungs 2 S => tWt ω sh p.1.1 p.2 p.1.2 := by
  unfold tWt tPlaq
  refine continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun i _ => ?_
  exact ω.cont.comp (by fun_prop)

theorem continuous_stepW : Continuous fun p : Links 2 S × Links 2 S => stepW ω sh p.1 p.2 := by
  unfold stepW
  have h := continuous_parametric_integral_of_continuous (μ := rungHaar 2 S) (s := Set.univ)
    (f := fun (p : Links 2 S × Links 2 S) (W : Rungs 2 S) => tWt ω sh p.1 W p.2) (continuous_tWt ω sh) isCompact_univ
  simpa using h

/-- **The weighted transfer kernel of the slice `S`.** -/
def siteKernelW : C(Links 2 S × Links 2 S, ℝ) :=
  ⟨fun p => sHalf ω sh p.1 * stepW ω sh p.1 p.2 * sHalf ω sh p.2,
    (((continuous_sHalf ω sh).comp continuous_fst).mul (continuous_stepW ω sh)).mul ((continuous_sHalf ω sh).comp continuous_snd)⟩

theorem siteKernelW_apply (U V : Links 2 S) : siteKernelW ω sh (U, V) = sHalf ω sh U * stepW ω sh U V * sHalf ω sh V := rfl

/-- The six planes as pairs. -/
theorem prod_planes4 (g : Fin 4 → Fin 4 → ℝ) :
    ∏ μ : Fin 4, ∏ ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), g μ ν = ∏ p : Plane, g p.1.1 p.1.2 := by
  simp only [Finset.prod_filter]
  rw [← Fintype.prod_prod_type' (f := fun μ ν : Fin 4 => if μ < ν then g μ ν else 1), ← Finset.prod_filter]
  exact Finset.prod_subtype _ (by simp) _

variable {n : ℕ} [NeZero n]

/-- **The weights in slices.** -/
theorem prodW_cut (U : ZMod n × S → Fin 4 → SUN 2) :
    prodW ω (timeSh n sh) (fun _ _ => 1) U =
      ∏ t : ZMod n, (sWt ω sh ((cut 2 n S U).2 t) * tWt ω sh ((cut 2 n S U).2 t) ((cut 2 n S U).1 t) ((cut 2 n S U).2 (t + 1))) := by
  unfold prodW
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold sWt tWt
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  simp only [pow_one]
  have hp := prod_planes4 (fun μ ν => ω.w (plaq4 (timeSh n sh) U (t, x) μ ν))
  beta_reduce at hp
  rw [← hp, Fin.prod_univ_succ (n := 3), mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_succ (n := 3)]
    simp only [Fin.not_lt_zero, if_false, one_mul, Fin.succ_lt_succ_iff]
    exact Finset.prod_congr rfl fun j _ => rfl
  · rw [Finset.prod_filter, Fin.prod_univ_succ (n := 3)]
    simp only [lt_irrefl, if_false, one_mul, Fin.succ_pos, if_true]
    exact Finset.prod_congr rfl fun i _ => rfl

/-- **On `ℤ/n × S` the weighted partition function is the cyclic integral of the weighted kernel.** -/
theorem partW_time : partW ω (timeSh n sh) (fun _ _ => 1) = cyclic (linkHaar 2 S) (siteKernelW ω sh) n := by
  let F : (ZMod n → Rungs 2 S) × (ZMod n → Links 2 S) → ℝ := fun p =>
    ∏ t : ZMod n, (sWt ω sh (p.2 t) * tWt ω sh (p.2 t) (p.1 t) (p.2 (t + 1)))
  have h1 : partW ω (timeSh n sh) (fun _ _ => 1) =
      ∫ p, F p ∂((Measure.pi fun _ : ZMod n => rungHaar 2 S).prod (Measure.pi fun _ : ZMod n => linkHaar 2 S)) := by
    rw [← (measurePreserving_cutLinks (N := 2) (n := n) (S := S)).integral_comp' (f := cut 2 n S)]
    unfold partW
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [F, prodW_cut]
  have hc : Continuous F := by
    refine continuous_finsetProd _ fun t _ => ?_
    refine ((continuous_sWt ω sh).comp (by fun_prop)).mul ?_
    exact (continuous_tWt ω sh).comp
      (f := fun p : (ZMod n → Rungs 2 S) × (ZMod n → Links 2 S) => ((p.2 t, p.2 (t + 1)), p.1 t)) (by fun_prop)
  rw [h1, integral_prod_symm _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  unfold cyclic
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  show ∫ W, F (W, U) ∂(Measure.pi fun _ : ZMod n => rungHaar 2 S) = ∏ t, siteKernelW ω sh (U t, U (t + 1))
  have hF : ∀ W : ZMod n → Rungs 2 S, F (W, U) = (∏ t, sWt ω sh (U t)) * ∏ t, tWt ω sh (U t) (W t) (U (t + 1)) := fun W => by
    show ∏ t : ZMod n, (sWt ω sh (U t) * tWt ω sh (U t) (W t) (U (t + 1))) = _
    rw [Finset.prod_mul_distrib]
  simp only [hF]
  rw [integral_const_mul, integral_fintype_prod_eq_prod (f := fun t (W : Rungs 2 S) => tWt ω sh (U t) W (U (t + 1)))]
  have hsq : ∏ t, sWt ω sh (U t) = (∏ t, sHalf ω sh (U t)) * ∏ t, sHalf ω sh (U (t + 1)) := by
    have hr : ∏ t, sHalf ω sh (U (t + 1)) = ∏ t, sHalf ω sh (U t) :=
      Equiv.prod_comp (Equiv.addRight (1 : ZMod n)) fun t => sHalf ω sh (U t)
    rw [hr, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ => ?_
    rw [← sHalf_sq, sq]
  rw [hsq, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [siteKernelW_apply]
  unfold stepW
  ring

end slice

/-! ## The cube -/

variable (ω : PlaqWeight 2)

theorem prod_planes3 (f : Fin 3 → Fin 3 → ℝ) :
    ∏ i : Fin 3, ∏ j ∈ Finset.univ.filter (fun j : Fin 3 => i < j), f i j = ∏ j : Fin 3, f (pl1 j) (pl2 j) := by
  simp only [Finset.prod_filter, Fin.prod_univ_three]
  simp [pl1, pl2]

/-- **On the cubic slice the weighted kernel is `kernelW`.** -/
theorem siteKernelW_cube (L : ℕ) [NeZero L] : siteKernelW ω (fun i (x : SliceSite L) => sliceShift x i) = kernelW ω L := by
  have hS : ∀ U : SliceConfig 2 L, sHalf ω (fun i (x : SliceSite L) => sliceShift x i) U = sliceW ω U := fun U => by
    unfold sHalf sliceW
    exact Finset.prod_congr rfl fun x _ => prod_planes3 fun i j => ω.v (slicePlaquette U x i j)
  ext ⟨U, V⟩
  rw [siteKernelW_apply, kernelW_apply, hS, hS]
  rfl

/-- The slices of the box `n × L × L × L`. -/
theorem partW_time_cube (n L : ℕ) [NeZero n] [NeZero L] :
    partW ω (timeSh n fun i (x : SliceSite L) => sliceShift x i) (fun _ _ => 1) = boxW ω n L L L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne L)
  unfold boxW
  refine partW_relabel ω _ _ (Equiv.prodCongr (Equiv.refl (ZMod (m + 1))) (cubeSites l)) (fun μ x => ?_)
  refine Fin.cases ?_ (fun i => ?_) μ
  · exact Prod.ext (finRotate_apply x.1).symm rfl
  · exact Prod.ext rfl (cubeSites_shift l i x.2)

/-- **The weighted box partition function as a trace**: `boxW ω n L L L = cyclic (kernelW ω L) n`. -/
theorem boxW_cube (n L : ℕ) [NeZero n] [NeZero L] : boxW ω n L L L = cyclic (sliceHaar 2 L) (kernelW ω L) n := by
  rw [← siteKernelW_cube ω L, ← partW_time_cube ω n L]
  exact partW_time ω _

/-- **The bridge: SameTable's box defect is PurityStep's, for every plaquette weight.** -/
theorem defB_eq_defW (n : ℕ) : defB ω (n + 1) = RH.BoxPurity.defW ω n := by
  have : NeZero (2 * (n + 1)) := ⟨by omega⟩
  unfold defB RH.BoxPurity.defW
  rw [boxW_cube ω (2 * (n + 1)) (2 * (n + 1)), boxW_cube ω (n + 1) (2 * (n + 1))]

/-- **PurityStep's strong-coupling bound for `defB`**: influence `τ` with `τ(s + 1/s + 12) < 1` gives `defB ω (n + 1) ≤ κ (n + 1)³/s^{n+1}`. -/
theorem defB_le_of_infl {τ s : ℝ} (h : RH.SpectralWeight.Infl ω τ) (hs : 1 ≤ s) (hα : τ * (s + s⁻¹ + 12) < 1) (n : ℕ) :
    defB ω (n + 1) ≤ 24 * (48 * s * (ω.c⁻¹) ^ 12) * (((n + 1 : ℕ) : ℝ) ^ 3 / s ^ (n + 1)) := by
  rw [defB_eq_defW]
  exact RH.BoxPurity.defW_le_of_infl ω h hs hα n

/-- **A weight of influence below `1/14` has a pure box at every large side.** -/
theorem eventually_defB_small {τ : ℝ} (h : RH.SpectralWeight.Infl ω τ) (hτ : 14 * τ < 1) :
    ∀ᶠ L in atTop, defB ω L ≤ 1 / 100 := by
  set s := 2 - 14 * τ with hs
  have hs1 : 1 < s := by rw [hs]; linarith
  have hs0 : 0 < s := by linarith
  have hα : τ * (s + s⁻¹ + 12) < 1 := by
    have h0 := h.nonneg
    have e : s + s⁻¹ ≤ 2 + (1 - 14 * τ) ^ 2 := by
      rw [← le_sub_iff_add_le', inv_le_iff_one_le_mul₀ hs0, hs]
      nlinarith [mul_nonneg (sq_nonneg (1 - 14 * τ)) (by linarith : 0 ≤ 1 - 14 * τ)]
    calc τ * (s + s⁻¹ + 12) ≤ τ * (14 + (1 - 14 * τ) ^ 2) := mul_le_mul_of_nonneg_left (by linarith) h0
      _ < 1 := by nlinarith [mul_nonneg h0 (by linarith : 0 ≤ 1 - 14 * τ), sq_nonneg (1 - 14 * τ)]
  set κ := 24 * (48 * s * (ω.c⁻¹) ^ 12) with hκ
  have ht : Tendsto (fun n : ℕ => κ * ((n : ℝ) ^ 3 / s ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 3 hs1).const_mul κ
  filter_upwards [ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 100 by norm_num)), eventually_ge_atTop 1] with L hL hL1
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 1 := ⟨L - 1, by omega⟩
  exact (defB_le_of_infl ω h hs1.le hα n).trans hL

/-- **The end input of the repaired descent, discharged by influence**: if the weight after `j` steps from Wilson's weight at `P` has influence
below `1/14`, then from some side `L₁` on `WilsonStop P j L` is `Purer` at the `j` steps alone. -/
theorem wilsonStop_of_infl {P : ℝ} (hP : 0 ≤ P) {j : ℕ} {τ : ℝ} (h : RH.SpectralWeight.Infl (mkIter j (wilson 2 hP)) τ)
    (hτ : 14 * τ < 1) :
    ∃ L₁ : ℕ, ∀ L, L₁ ≤ L → (∀ i < j, Purer (mkIter i (wilson 2 hP)) (2 ^ (j - 1 - i) * L)) → WilsonStop P hP j L := by
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (eventually_defB_small _ h hτ)
  exact ⟨L₁, fun L hL hs => ⟨hs, hL₁ L hL⟩⟩

/-- **The gap at `P` from the steps alone**, when the stopped weight has influence below `1/14`. -/
theorem uniformGap_of_steps_infl {P : ℝ} (hP : 0 ≤ P) {j : ℕ} {τ : ℝ} (h : RH.SpectralWeight.Infl (mkIter j (wilson 2 hP)) τ)
    (hτ : 14 * τ < 1) : ∃ L₁ : ℕ, ∀ L, max L₁ 2 ≤ L → (∀ i < j, Purer (mkIter i (wilson 2 hP)) (2 ^ (j - 1 - i) * L)) →
      UniformGap 2 P := by
  obtain ⟨L₁, hL₁⟩ := wilsonStop_of_infl hP h hτ
  refine ⟨L₁, fun L hL hs => uniformGap_of_stop hP ?_ (hL₁ L (le_trans (le_max_left _ _) hL) hs)⟩
  have h2 : 2 ≤ L := le_trans (le_max_right _ _) hL
  exact h2.trans (Nat.le_mul_of_pos_left _ (Nat.one_le_two_pow))

end RH.YMLight
