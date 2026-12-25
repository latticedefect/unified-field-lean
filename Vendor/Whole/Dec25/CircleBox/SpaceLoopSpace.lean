import Vendor.Whole.Dec25.CircleBox.SpaceStep
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Kernel.CondDistrib

/-!
# The space of closed paths of the table

* `exists_invLimit`: a sequence of standard Borel probability spaces with measure-preserving maps `Y_{n+1} → Y_n` has an inverse limit.
  Mathlib has the theorem of Ionescu-Tulcea (`trajMeasure`), used here with the conditional distributions of the maps.
* `loopM T t m`: the measure on the loops of `2^m` points, the product of the heat kernels at the time `t/2^m` along the loop.
  `loopM_restrict`: forgetting every second point takes level `m + 1` to level `m`, `m ≥ 1` (the semigroup law of the heat kernel).
* `exists_path`: **one finite measure space `Ω` that carries the loops of all levels**: the closed paths of length `t` of one table, seen at
  the dyadic times.
* `array_int`: an integral over `N` loops is an integral over `2^m` configurations of `N` tables: the exchange of the two directions.

Used by name: `tk_spec` (`SpaceStep.lean`), `fold`, `ae_pair` (`SpaceLoops.lean`), `HasK.ae_unique` (`SpacePositive.lean`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.GravityLaw.CircleBox

open RH.GravityLaw.ManyPoints MeasureTheory Filter Set Function UpperHalfPlane RH.BilliardBound ProbabilityTheory

open scoped Topology ENNReal ComplexConjugate InnerProductSpace Real

/-! ## 1. Inverse limits -/

/-- **The inverse limit of a sequence of probability spaces.** -/
theorem exists_invLimit {Y : ℕ → Type} [∀ n, MeasurableSpace (Y n)] [∀ n, StandardBorelSpace (Y n)] [∀ n, Nonempty (Y n)]
    (ρ : ∀ n, Measure (Y n)) [∀ n, IsProbabilityMeasure (ρ n)] (r : ∀ n, Y (n + 1) → Y n) (hr : ∀ n, Measurable (r n))
    (h : ∀ n, (ρ (n + 1)).map (r n) = ρ n) : ∃ μ : Measure (∀ n, Y n), IsProbabilityMeasure μ ∧ (∀ n, μ.map (fun x => x n) = ρ n) ∧
      ∀ᵐ x ∂μ, ∀ n, r n (x (n + 1)) = x n := by
  let η : ∀ n, Kernel (Y n) (Y (n + 1)) := fun n => condDistrib id (r n) (ρ (n + 1))
  let e : ∀ n, (∀ i : Finset.Iic n, Y i) → Y n := fun n x => x ⟨n, Finset.mem_Iic.2 le_rfl⟩
  have he : ∀ n, Measurable (e n) := fun n => measurable_pi_apply _
  let κ : ∀ n, Kernel (∀ i : Finset.Iic n, Y i) (Y (n + 1)) := fun n => (η n).comap (e n) (he n)
  have hκ : ∀ n, IsMarkovKernel (κ n) := fun n => inferInstance
  let μ : Measure (∀ n, Y n) := Kernel.trajMeasure (ρ 0) κ
  have hjoint : ∀ n, μ.map (fun x => x n) = ρ n → μ.map (fun x => (x n, x (n + 1))) = (ρ (n + 1)).map fun y => (r n y, y) := fun n hn => by
    have h1 : (μ.map (Preorder.frestrictLe n)) ⊗ₘ κ n = μ.map fun x => (Preorder.frestrictLe n x, x (n + 1)) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    have h2 : (ρ (n + 1)).map (r n) ⊗ₘ η n = (ρ (n + 1)).map fun y => (r n y, id y) := compProd_map_condDistrib measurable_id.aemeasurable
    rw [h, ← hn] at h2
    have hpm : Measurable (Prod.map (e n) (id : Y (n + 1) → Y (n + 1))) := (he n).prodMap measurable_id
    have h3 : (μ.map fun x => x n) ⊗ₘ η n = ((μ.map (Preorder.frestrictLe n)) ⊗ₘ κ n).map (Prod.map (e n) id) := by
      have hre : (fun x : ∀ n, Y n => x n) = e n ∘ Preorder.frestrictLe n := rfl
      rw [hre, ← Measure.map_map (he n) (Preorder.measurable_frestrictLe n)]
      have : IsProbabilityMeasure (μ.map (Preorder.frestrictLe n)) :=
        Measure.isProbabilityMeasure_map (Preorder.measurable_frestrictLe n).aemeasurable
      have : IsProbabilityMeasure ((μ.map (Preorder.frestrictLe n)).map (e n)) := Measure.isProbabilityMeasure_map (he n).aemeasurable
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply hpm hs, Measure.compProd_apply hs, Measure.compProd_apply (hpm hs), lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (he n)]
      rfl
    have h4 : (fun x : ∀ n, Y n => (x n, x (n + 1))) = Prod.map (e n) id ∘ fun x => (Preorder.frestrictLe n x, x (n + 1)) := rfl
    rw [h4, ← Measure.map_map hpm ((Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply _)), ← h1, ← h3, h2]
    rfl
  have hlaw : ∀ n, μ.map (fun x => x n) = ρ n := fun n => by
    induction n with
    | zero =>
      have h1 : (fun x : ∀ n, Y n => x 0) = e 0 ∘ Preorder.frestrictLe 0 := rfl
      have h2 : μ.map (Preorder.frestrictLe 0) = (ρ 0).map (MeasurableEquiv.piUnique fun i : Finset.Iic 0 => Y i).symm := by
        show (Kernel.traj κ 0 ∘ₘ _).map _ = _
        rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
        rfl
      rw [h1, ← Measure.map_map (he 0) (Preorder.measurable_frestrictLe 0), h2]
      exact (Measure.map_map (he 0) (MeasurableEquiv.measurable _)).trans Measure.map_id
    | succ n ih =>
      have h1 := congrArg (Measure.map Prod.snd) (hjoint n ih)
      rw [Measure.map_map measurable_snd ((measurable_pi_apply _).prodMk (measurable_pi_apply _))] at h1
      exact h1.trans ((Measure.map_map measurable_snd ((hr n).prodMk measurable_id)).trans Measure.map_id)
  refine ⟨μ, inferInstance, hlaw, ae_all_iff.2 fun n => ?_⟩
  have hs : MeasurableSet {p : Y n × Y (n + 1) | r n p.2 = p.1} := measurableSet_eq_fun ((hr n).comp measurable_snd) measurable_fst
  have h1 : ∀ᵐ p ∂μ.map (fun x => (x n, x (n + 1))), r n p.2 = p.1 := by
    rw [hjoint n (hlaw n)]
    exact (ae_map_iff ((hr n).prodMk measurable_id).aemeasurable hs).2 (ae_of_all _ fun y => rfl)
  exact (ae_map_iff ((measurable_pi_apply _).prodMk (measurable_pi_apply _)).aemeasurable hs).1 h1

/-! ## 2. Exchanging the directions of an array -/

section array

variable {X : Type} [MeasurableSpace X] (ν : Measure X) [SigmaFinite ν]

theorem mp_uncurry {I J : Type} [Fintype I] [Fintype J] : MeasurePreserving (fun (z : I → J → X) (p : I × J) => z p.1 p.2)
    (Measure.pi fun _ : I => Measure.pi fun _ : J => ν) (Measure.pi fun _ : I × J => ν) := by
  have hm : Measurable fun (z : I → J → X) (p : I × J) => z p.1 p.2 :=
    measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun (z : I → J → X) (p : I × J) => z p.1 p.2) ⁻¹' Set.pi univ s = Set.pi univ fun i => Set.pi univ fun j => s (i, j) := by
    ext z
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, Prod.forall]
  rw [this, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type]

theorem mp_uncurry' {I J : Type} [Fintype I] [Fintype J] : MeasurePreserving (fun (z : J → I → X) (p : I × J) => z p.2 p.1)
    (Measure.pi fun _ : J => Measure.pi fun _ : I => ν) (Measure.pi fun _ : I × J => ν) := by
  have hm : Measurable fun (z : J → I → X) (p : I × J) => z p.2 p.1 :=
    measurable_pi_lambda _ fun p => (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun (z : J → I → X) (p : I × J) => z p.2 p.1) ⁻¹' Set.pi univ s = Set.pi univ fun j => Set.pi univ fun i => s (i, j) := by
    ext z
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, Prod.forall]
    exact forall_comm
  rw [this, Measure.pi_pi]
  simp only [Measure.pi_pi]
  rw [Fintype.prod_prod_type, Finset.prod_comm]

/-- **An array read along its columns or along its rows.** -/
theorem lint_flip {I J : Type} [Fintype I] [Fintype J] {Φ : (J → I → X) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ x, Φ x ∂Measure.pi (fun _ : J => Measure.pi fun _ : I => ν) =
      ∫⁻ z, Φ (fun j i => z i j) ∂Measure.pi fun _ : I => Measure.pi fun _ : J => ν := by
  let V : (I × J → X) → J → I → X := fun g j i => g (i, j)
  have hV : Measurable V := measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun i => measurable_pi_apply (i, j)
  exact (lint_mp (mp_uncurry' ν) (hΦ.comp hV)).symm.trans (lint_mp (mp_uncurry ν) (hΦ.comp hV))

theorem lint_pi_density {J : Type} [Fintype J] {D : X → ℝ≥0∞} (hD : Measurable D) [SigmaFinite (ν.withDensity D)] {Φ : (J → X) → ℝ≥0∞}
    (hΦ : Measurable Φ) : ∫⁻ x, Φ x ∂Measure.pi (fun _ : J => ν.withDensity D) = ∫⁻ x, (∏ j, D (x j)) * Φ x ∂Measure.pi fun _ : J => ν := by
  have hP : Measurable fun x : J → X => ∏ j, D (x j) := Finset.measurable_fun_prod _ fun j _ => hD.comp (measurable_pi_apply j)
  have : Measure.pi (fun _ : J => ν.withDensity D) = (Measure.pi fun _ : J => ν).withDensity fun x => ∏ j, D (x j) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have e : ∀ x : J → X, (Set.pi univ s).indicator (fun x => ∏ j, D (x j)) x = ∏ j, (s j).indicator D (x j) := fun x => by
      by_cases hx : x ∈ Set.pi univ s
      · rw [indicator_of_mem hx]
        exact Finset.prod_congr rfl fun j _ => (indicator_of_mem (hx j trivial) _).symm
      · rw [indicator_of_notMem hx]
        obtain ⟨j, hj⟩ : ∃ j, x j ∉ s j := by simpa [Set.mem_pi] using hx
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (indicator_of_notMem hj _)).symm
    simp only [e]
    rw [lint_pi ν fun j => hD.indicator (hs j)]
    exact Finset.prod_congr rfl fun j _ => by rw [withDensity_apply _ (hs j), lintegral_indicator (hs j)]
  rw [this, lintegral_withDensity_eq_lintegral_mul _ hP hΦ]
  rfl

end array

/-! ## 3. The loops of one table -/

variable {κ : Type*} (T : WaveSystem κ)

/-- The product of the heat kernels along a loop. -/
def lD (s : ℝ) (m : ℕ) (x : Lev m → ℍ) : ℝ≥0∞ := ∏ i, tk T s (x i) (x (lsucc m i))

theorem measurable_lD {s : ℝ} (hs : 0 < s) (m : ℕ) : Measurable (lD T s m) :=
  Finset.measurable_fun_prod _ fun _ _ => meas_pair (tk_spec T hs).1 _ _

/-- **The measure on the loops of `2^m` points of one table.** -/
def loopM (t : ℝ) (m : ℕ) : Measure (Lev m → ℍ) := (Measure.pi fun _ => muT).withDensity (lD T (t / 2 ^ m) m)

/-- The semigroup law of the heat kernel. -/
theorem tk_semigroup {s : ℝ} (hs : 0 < s) : ∀ᵐ p ∂muT.prod muT, kc muT (tk T (s / 2)) (tk T (s / 2)) p.1 p.2 = tk T s p.1 p.2 := by
  have := T.countable_index
  obtain ⟨A, hA, hAb⟩ := (tk_spec T (half_pos hs)).2.2.1
  obtain ⟨B, hB, hBb⟩ := (tk_spec T hs).2.2.1
  have hAA := hA.comp hA
  have e : A ∘L A = B := ext_basis T.b fun j => by
    rw [ContinuousLinearMap.comp_apply, hAb, map_smul, hAb, hBb, smul_smul, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  rw [e] at hAA
  exact (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hAA.meas hB.meas)).2 (hAA.ae_unique hB T.b)

variable {t : ℝ} (ht : 0 < t)
include ht

/-- **Forgetting every second point.** -/
theorem loopM_restrict (q : ℕ) : (loopM T t (q + 1 + 1)).map (fun x i => x (i, false)) = loopM T t (q + 1) := by
  have hs : 0 < t / 2 ^ (q + 1) := by positivity
  have hs2 : 0 < t / 2 ^ (q + 1 + 1) := by positivity
  have e : t / 2 ^ (q + 1 + 1) = t / 2 ^ (q + 1) / 2 := by rw [pow_succ 2 (q + 1)]; field_simp
  have hm : Measurable fun (x : Lev (q + 1 + 1) → ℍ) (i : Lev (q + 1)) => x (i, false) :=
    measurable_pi_lambda _ fun i => measurable_pi_apply (X := fun _ : Lev (q + 1 + 1) => ℍ) (i, false)
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfm : Measurable fun x : Lev (q + 1 + 1) → ℍ => f fun i => x (i, false) := hf.comp hm
  refine (lintegral_map hf hm).trans ((lintegral_withDensity_eq_lintegral_mul _ (measurable_lD T hs2 _) hfm).trans
    (Eq.trans ?_ (lintegral_withDensity_eq_lintegral_mul _ (measurable_lD T hs _) hf).symm))
  have hk := (tk_spec T hs2).1
  have h1 := fold muT (lsucc (q + 1)) hf hk hk
  have h2 : ∫⁻ ω, f ω * ∏ i, kc muT (tk T (t / 2 ^ (q + 1 + 1))) (tk T (t / 2 ^ (q + 1 + 1))) (ω i) (ω (lsucc (q + 1) i))
      ∂Measure.pi (fun _ : Lev (q + 1) => muT) = ∫⁻ ω, (lD T (t / 2 ^ (q + 1)) (q + 1) * f) ω ∂Measure.pi fun _ => muT := by
    refine lintegral_congr_ae ?_
    have h3 := tk_semigroup T hs
    rw [← e] at h3
    have h4 : ∀ i, ∀ᵐ ω ∂Measure.pi (fun _ : Lev (q + 1) => muT), kc muT (tk T (t / 2 ^ (q + 1 + 1))) (tk T (t / 2 ^ (q + 1 + 1)))
        (ω i) (ω (lsucc (q + 1) i)) = tk T (t / 2 ^ (q + 1)) (ω i) (ω (lsucc (q + 1) i)) := fun i =>
      ae_pair muT (lsucc_ne q i) (P := fun x y => kc muT (tk T (t / 2 ^ (q + 1 + 1))) (tk T (t / 2 ^ (q + 1 + 1))) x y =
        tk T (t / 2 ^ (q + 1)) x y) h3
    filter_upwards [ae_all_iff.2 h4] with ω hω
    rw [Finset.prod_congr rfl fun i _ => hω i, Pi.mul_apply, mul_comm]
    rfl
  rw [← h2, ← h1]
  refine lintegral_congr fun ω => ?_
  rw [Pi.mul_apply, mul_comm]
  exact congrArg (f (fun i => ω (i, false)) * ·) (prod_lev_succ (q + 1) fun i => tk T _ (ω i) (ω (lsucc (q + 1 + 1) i)))

theorem loopM_univ (q : ℕ) : loopM T t (q + 1) univ = hsq muT (tk T (t / 2)) := by
  induction q with
  | zero =>
    have hs : 0 < t / 2 ^ (0 + 1) := by positivity
    have h := cyc_succ_eq muT 0 (tk_spec T hs).1 (tk_spec T hs).2.1
    unfold loopM
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine Eq.trans h ?_
    simp
  | succ q ih =>
    rw [← ih, ← loopM_restrict T ht q, Measure.map_apply _ MeasurableSet.univ, preimage_univ]
    exact measurable_pi_lambda _ fun i => measurable_pi_apply (X := fun _ : Lev (q + 1 + 1) => ℍ) (i, false)

theorem mass_ne : hsq muT (tk T (t / 2)) ≠ ∞ ∧ hsq muT (tk T (t / 2)) ≠ 0 := by
  have := T.countable_index
  have := T.infinite_index
  obtain ⟨A, hA, hAb⟩ := (tk_spec T (half_pos ht)).2.2.1
  refine ⟨hA.fin, fun h0 => ?_⟩
  have h1 := hA.tsum_enorm T.b
  rw [h0, ENNReal.tsum_eq_zero] at h1
  have j := Classical.arbitrary κ
  have h2 : A (T.b j) = 0 := by simpa using h1 j
  rw [hAb] at h2
  have h3 : ‖((Real.exp (-(t / 2 * T.ev j)) : ℝ) : ℂ) • T.b j‖ = 0 := by rw [h2, norm_zero]
  rw [norm_smul, T.b.orthonormal.1 j, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h3
  exact (Real.exp_pos _).ne' h3

theorem loopM_finite (q : ℕ) : IsFiniteMeasure (loopM T t (q + 1)) := ⟨by
  rw [loopM_univ T ht]; exact lt_top_iff_ne_top.2 (mass_ne T ht).1⟩

/-- **The space of closed paths**: one finite measure space with the loops of every level. -/
theorem exists_path : ∃ (μ : Measure (∀ n : ℕ, Lev (n + 1) → ℍ)), IsFiniteMeasure μ ∧
    (∀ n, MeasurePreserving (fun x : ∀ n : ℕ, Lev (n + 1) → ℍ => x n) μ (loopM T t (n + 1))) ∧
    ∀ᵐ x ∂μ, ∀ n (i : Lev (n + 1)), x (n + 1) (i, false) = x n i := by
  obtain ⟨hc1, hc0⟩ := mass_ne T ht
  set c := hsq muT (tk T (t / 2))
  let ρ : ∀ n, Measure (Lev (n + 1) → ℍ) := fun n => c⁻¹ • loopM T t (n + 1)
  have hρ : ∀ n, IsProbabilityMeasure (ρ n) := fun n => ⟨by
    show c⁻¹ • loopM T t (n + 1) univ = 1
    rw [loopM_univ T ht, smul_eq_mul, ENNReal.inv_mul_cancel hc0 hc1]⟩
  obtain ⟨μ, hμ, h1, h2⟩ := exists_invLimit ρ (fun n x i => x (i, false))
    (fun n => measurable_pi_lambda _ fun i => measurable_pi_apply (X := fun _ : Lev (n + 1 + 1) => ℍ) (i, false)) fun n => by
      show (c⁻¹ • loopM T t (n + 1 + 1)).map _ = c⁻¹ • loopM T t (n + 1)
      rw [Measure.map_smul, loopM_restrict T ht n]
  refine ⟨c • μ, ⟨?_⟩, fun n => ⟨measurable_pi_apply n, ?_⟩, ?_⟩
  · rw [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]; exact lt_top_iff_ne_top.2 hc1
  · rw [Measure.map_smul, h1]
    show c • c⁻¹ • loopM T t (n + 1) = _
    rw [smul_smul, ENNReal.mul_inv_cancel hc0 hc1, one_smul]
  · refine Measure.ae_smul_measure ?_ c
    filter_upwards [h2] with x hx n i
    exact congrFun (hx n) i

/-- **`N` loops are a loop of configurations of `N` tables.** -/
theorem array_int {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {q : ℕ} {p : Ω → Lev (q + 1) → ℍ}
    (hp : MeasurePreserving p μ (loopM T t (q + 1))) (N : ℕ) {Φ : (Fin N → Lev (q + 1) → ℍ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ ω, Φ (fun j => p (ω j)) ∂Measure.pi (fun _ : Fin N => μ) = ∫⁻ z : Lev (q + 1) → Fin N → ℍ,
      Φ (fun j i => z i j) * ∏ i, tkN T N (t / 2 ^ (q + 1)) (z i) (z (lsucc (q + 1) i)) ∂Measure.pi fun _ => muN N := by
  have hs : 0 < t / 2 ^ (q + 1) := by positivity
  have hfin := loopM_finite T ht q
  have h1 := lint_mp (measurePreserving_pi (fun _ : Fin N => μ) (fun _ : Fin N => loopM T t (q + 1)) fun _ => hp) hΦ
  have hfin' : IsFiniteMeasure ((Measure.pi fun _ : Lev (q + 1) => muT).withDensity (lD T (t / 2 ^ (q + 1)) (q + 1))) := hfin
  have h2 := lint_pi_density (Measure.pi fun _ : Lev (q + 1) => muT) (J := Fin N) (measurable_lD T hs (q + 1)) hΦ
  have hm : Measurable fun x : Fin N → Lev (q + 1) → ℍ => (∏ j, lD T (t / 2 ^ (q + 1)) (q + 1) (x j)) * Φ x :=
    (Finset.measurable_fun_prod _ fun j _ => (measurable_lD T hs _).comp (measurable_pi_apply j)).mul hΦ
  refine h1.symm.trans (h2.trans ((lint_flip muT hm).trans (lintegral_congr fun z => ?_)))
  simp only
  rw [mul_comm]
  congr 1
  unfold lD tkN
  exact Finset.prod_comm

end RH.GravityLaw.CircleBox

#print axioms RH.GravityLaw.CircleBox.exists_invLimit
#print axioms RH.GravityLaw.CircleBox.exists_path
#print axioms RH.GravityLaw.CircleBox.array_int
