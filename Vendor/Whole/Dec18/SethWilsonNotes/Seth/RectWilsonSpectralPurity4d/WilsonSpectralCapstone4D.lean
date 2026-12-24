import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonSpectralPurity4d.CompactPSDTrace
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonSpectralPurity4d.RectangularWilsonBase
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonSpectralPurity4d.PeriodicArcsCore
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # 4D Rectangular `SU(2)` Wilson Spectral Realization, Conditional Rate, and Strong-Coupling Witness
Module D2 of the 4D rectangular `SU(2)` Wilson spectral realization & purity packet (`YMCentre.Spectral`).
Scope & honesty: `clay_complete = false`; `0` Clay seams closed.
- `wilsonCoupledBox4D`: exact 4D `SU(2)` Wilson `CoupledBoxData 3` for all `β ≥ 0` (zero gap presupposed).
- `wilson_conditional_physical_rate`: explicit conditional physical-rate transfer; supplying `u₀(β_k) < 1/80`
  with `a_k * L₀(β_k) ≤ C_phys` along a continuum refinement sequence in Regime II remains open.
- `wilson_strong_coupling_purity_and_gap`: unconditional strong-coupling non-vacuity witness (`0 ≤ β ≤ 1 / 310000`).
  Gate K1 warning: this strong-coupling bound also holds for 4D `U(1)` (`1 / 310000 ≪ 1.01`) and does not address Regime II. -/
noncomputable section
namespace YMCentre.Spectral
open MeasureTheory YMCentre.Toy2D
open YMCentre.Compactified (halfReTr)
open YMCentre.IR.CoupledPurityDoubling4D (CoupledBoxData)

/-! ### 1. Cyclic Slice Product Equals Iterated Kernel Trace -/
lemma continuousMap_prod_sm {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (K : C(Ω × Ω, ℝ)) : StronglyMeasurable (K : Ω × Ω → ℝ) := by
  let S : Set C(Ω × Ω, ℝ) := Set.range (fun a : C(Ω, ℝ) => a.comp ContinuousMap.fst) ∪ Set.range (fun b : C(Ω, ℝ) => b.comp ContinuousMap.snd)
  let A : Subalgebra ℝ C(Ω × Ω, ℝ) := Algebra.adjoin ℝ S
  have hsep : A.SeparatesPoints := fun p q hpq => by
    have h1 : ∀ {x y : Ω}, x ≠ y → ∃ a : C(Ω, ℝ), a x ≠ a y := fun {x y} hxy => by
      obtain ⟨a, ha0, ha1, _⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton isClosed_singleton (Set.disjoint_singleton.2 hxy)
      exact ⟨a, by rw [ha0 rfl, ha1 rfl]; exact zero_ne_one⟩
    by_cases h : p.1 ≠ q.1
    · obtain ⟨a, ha⟩ := h1 h; exact ⟨⇑(a.comp ContinuousMap.fst), ⟨a.comp ContinuousMap.fst, Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩), rfl⟩, ha⟩
    · obtain ⟨b, hb⟩ := h1 (fun h2 => hpq (Prod.ext (not_ne_iff.1 h) h2))
      exact ⟨⇑(b.comp ContinuousMap.snd), ⟨b.comp ContinuousMap.snd, Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩), rfl⟩, hb⟩
  have hsm : ∀ g ∈ A, StronglyMeasurable (g : Ω × Ω → ℝ) := fun g hg =>
    Algebra.adjoin_induction (s := S) (p := fun g _ => StronglyMeasurable (g : Ω × Ω → ℝ))
      (mem := fun _ hx => by
        rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · exact (a.continuous.measurable.comp measurable_fst).stronglyMeasurable
        · exact (b.continuous.measurable.comp measurable_snd).stronglyMeasurable)
      (algebraMap := fun r => by change StronglyMeasurable fun _ : Ω × Ω => r; exact stronglyMeasurable_const)
      (add := fun _ _ _ _ hu hv => hu.add hv) (mul := fun _ _ _ _ hu hv => hu.mul hv) hg
  have hex : ∀ n : ℕ, ∃ g ∈ A, ‖g - K‖ < ((n : ℝ) + 1)⁻¹ := fun n => by
    obtain ⟨⟨g, hg⟩, hlt⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hsep K ((n : ℝ) + 1)⁻¹ (by positivity)
    exact ⟨g, hg, hlt⟩
  choose g hg hgn using hex
  refine stronglyMeasurable_of_tendsto Filter.atTop (fun n => hsm (g n) (hg n)) (tendsto_pi_nhds.2 fun p => ?_)
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹; refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]; refine (ContinuousMap.norm_coe_le_norm (g n - K) p).trans_lt ((hgn n).trans ?_)
  rw [inv_lt_comm₀ (by positivity) hε]; exact hN.trans_le (by exact_mod_cast (Nat.le_succ N).trans (Nat.succ_le_succ hn))

private lemma measurable_snoc_prod {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (i : Fin (k + 1)) :
    Measurable fun p : Ω × (Fin k → Ω) => (Fin.snoc p.2 p.1 : Fin (k + 1) → Ω) i :=
  Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_fst) (fun j => by simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_snd) i

lemma chain_integral {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : C(Ω × Ω, ℝ)) (hKsm : StronglyMeasurable (K : Ω × Ω → ℝ)) :
    ∀ (m : ℕ) (x y : Ω), ∫ s : Fin m → Ω, ∏ i : Fin (m + 1), K ((Fin.cons x s : Fin (m + 1) → Ω) i, (Fin.snoc s y : Fin (m + 1) → Ω) i) ∂(Measure.pi fun _ => μ) = kernelPow μ K m (x, y) := by
  intro m; induction m with
  | zero =>
    intro x y
    have h0 : ∀ s : Fin 0 → Ω, ∏ i : Fin 1, K ((Fin.cons x s : Fin 1 → Ω) i, (Fin.snoc s y : Fin 1 → Ω) i) = K (x, y) := fun s => by rw [Fin.prod_univ_one, Fin.cons_zero, Fin.snoc_zero]
    simp only [h0, integral_const, probReal_univ, one_smul, kernelPow_zero]
  | succ m ih =>
    intro x y
    have he : ∀ p : Ω × (Fin m → Ω), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Ω) (Fin.last m)).symm p = (Fin.snoc p.2 p.1 : Fin (m + 1) → Ω) := fun p => by
      change Fin.insertNth (α := fun _ : Fin (m + 1) => Ω) (Fin.last m) p.1 p.2 = Fin.snoc p.2 p.1; exact Fin.insertNth_last' p.1 p.2
    have hstep : ∀ p : Ω × (Fin m → Ω), ∏ i : Fin (m + 2), K ((Fin.cons x (Fin.snoc p.2 p.1 : Fin (m + 1) → Ω) : Fin (m + 2) → Ω) i, (Fin.snoc (Fin.snoc p.2 p.1 : Fin (m + 1) → Ω) y : Fin (m + 2) → Ω) i) =
        (∏ i : Fin (m + 1), K ((Fin.cons x p.2 : Fin (m + 1) → Ω) i, (Fin.snoc p.2 p.1 : Fin (m + 1) → Ω) i)) * K (p.1, y) := fun p => by
      rw [Fin.prod_univ_castSucc, Fin.snoc_last, show Fin.last (m + 1) = (Fin.last m).succ from Fin.ext rfl, Fin.cons_succ, Fin.snoc_last]
      congr 1; refine Finset.prod_congr rfl fun i _ => ?_; rw [Fin.snoc_castSucc]; congr 1; refine congrArg₂ Prod.mk ?_ rfl
      refine Fin.cases (by rw [show (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) from Fin.ext rfl, Fin.cons_zero, Fin.cons_zero])
        (fun j => by rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl, Fin.cons_succ, Fin.snoc_castSucc, Fin.cons_succ]) i
    have hcons : ∀ i : Fin (m + 1), Measurable fun p : Ω × (Fin m → Ω) => (Fin.cons x p.2 : Fin (m + 1) → Ω) i := fun i =>
      Fin.cases (by simp only [Fin.cons_zero]; exact measurable_const) (fun j => by simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd) i
    have hint : Integrable (fun p : Ω × (Fin m → Ω) => (∏ i : Fin (m + 1), K ((Fin.cons x p.2 : Fin (m + 1) → Ω) i, (Fin.snoc p.2 p.1 : Fin (m + 1) → Ω) i)) * K (p.1, y))
        (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
      (integrable_const (‖K‖ ^ (m + 1) * ‖K‖)).mono'
        ((Finset.stronglyMeasurable_fun_prod _ fun i _ => hKsm.comp_measurable ((hcons i).prodMk (measurable_snoc_prod i))).mul
          (hKsm.comp_measurable (measurable_fst.prodMk measurable_const))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [norm_mul, norm_prod]
          exact mul_le_mul ((Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ContinuousMap.norm_coe_le_norm K _).trans_eq (by simp))
            (ContinuousMap.norm_coe_le_norm K _) (norm_nonneg _) (pow_nonneg (norm_nonneg K) _))
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) (Fin.last m)).symm).integral_comp']
    simp_rw [he, hstep]; rw [integral_prod _ hint]; simp_rw [integral_mul_const, ih x]; rfl

private lemma zmod_finEquiv_val {n : ℕ} [NeZero n] : ∀ k : Fin n, (ZMod.finEquiv n k).val = k.1 := by
  cases n with | zero => intro k; exact k.elim0 | succ _ => intro _; rfl

/-- Periodic cyclic slice product of a continuous kernel equals its iterated-kernel trace. -/
theorem cyclic_trace_eq_iteratedKernelTrace {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : C(Ω × Ω, ℝ)) (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∫ s : ZMod n → Ω, ∏ t : ZMod n, K (s t, s (t + 1)) ∂(Measure.pi fun _ => μ) = iteratedKernelTrace μ K n := by
  let m := n - 2; have hm : m + 2 = n := by omega
  let e : Fin (m + 2) ≃ ZMod n := (finCongr hm).trans (ZMod.finEquiv n).toEquiv
  have hval : ∀ i : Fin (m + 2), (e i).val = i.1 := fun i => zmod_finEquiv_val (finCongr hm i)
  have h1val : (1 : ZMod n).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hadd_cast : ∀ j : Fin (m + 1), e j.castSucc + 1 = e j.succ := fun j => ZMod.val_injective n (by
    rw [ZMod.val_add, hval, hval, h1val, Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt (by have := j.2; omega)])
  have hadd_last : e (Fin.last (m + 1)) + 1 = e 0 := ZMod.val_injective n (by
    rw [ZMod.val_add, hval, hval, h1val, Fin.val_last, Fin.val_zero, show m + 1 + 1 = n by omega, Nat.mod_self])
  have hKsm : StronglyMeasurable (K : Ω × Ω → ℝ) := continuousMap_prod_sm K
  have he0 : ∀ p : Ω × (Fin (m + 1) → Ω), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => Ω) 0).symm p = Fin.cons p.1 p.2 := fun p => by
    change Fin.insertNth (α := fun _ : Fin (m + 2) => Ω) 0 p.1 p.2 = Fin.cons p.1 p.2; exact Fin.insertNth_zero' p.1 p.2
  have hprod : ∀ p : Ω × (Fin (m + 1) → Ω),
      ∏ t : ZMod n, K (MeasurableEquiv.piCongrLeft (fun _ : ZMod n => Ω) e (Fin.cons p.1 p.2) t,
          MeasurableEquiv.piCongrLeft (fun _ : ZMod n => Ω) e (Fin.cons p.1 p.2) (t + 1)) =
        ∏ i : Fin (m + 2), K ((Fin.cons p.1 p.2 : Fin (m + 2) → Ω) i, (Fin.snoc p.2 p.1 : Fin (m + 2) → Ω) i) := fun p => by
    rw [← e.prod_comp]; refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; refine congrArg₂ Prod.mk (by rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]) ?_
    refine Fin.lastCases (by rw [hadd_last, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Fin.cons_zero, Fin.snoc_last])
      (fun j => by rw [hadd_cast, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Fin.cons_succ, Fin.snoc_castSucc]) i
  have hcons : ∀ i : Fin (m + 2), Measurable fun p : Ω × (Fin (m + 1) → Ω) => (Fin.cons p.1 p.2 : Fin (m + 2) → Ω) i := fun i =>
    Fin.cases (by simp only [Fin.cons_zero]; exact measurable_fst) (fun j => by simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd) i
  have hint : Integrable (fun p : Ω × (Fin (m + 1) → Ω) => ∏ i : Fin (m + 2), K ((Fin.cons p.1 p.2 : Fin (m + 2) → Ω) i, (Fin.snoc p.2 p.1 : Fin (m + 2) → Ω) i))
      (μ.prod (Measure.pi fun _ : Fin (m + 1) => μ)) :=
    (integrable_const (‖K‖ ^ (m + 2))).mono'
      (Finset.stronglyMeasurable_fun_prod _ fun i _ => hKsm.comp_measurable ((hcons i).prodMk (measurable_snoc_prod i))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by rw [norm_prod]; exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ContinuousMap.norm_coe_le_norm K _).trans_eq (by simp))
  rw [← (measurePreserving_piCongrLeft (fun _ : ZMod n => μ) e).integral_comp', ← ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => μ) 0).symm).integral_comp']
  simp_rw [he0, hprod]; rw [integral_prod _ hint]; simp_rw [chain_integral μ K hKsm (m + 1), show m + 1 = n - 1 by omega]; rfl

/-! ### 2. Concrete 4D `SU(2)` Rectangular Wilson `CoupledBoxData 3` Realization -/
/-- Exact 4D `SU(2)` rectangular Wilson `CoupledBoxData 3` for all `β ≥ 0` (zero spectral gap presupposed). -/
def wilsonCoupledBox4D (β : ℝ) (hβ : 0 ≤ β) : YMCentre.IR.CoupledPurityDoubling4D.CoupledBoxData 3 where
  Z L := if h : ∀ μ, 1 ≤ L μ then @rectWilsonZ β L (fun μ => ⟨by have := h μ; omega⟩) else 1
  symm σ L hL := by
    have h1 : ∀ μ, 1 ≤ L μ := fun μ => by have := hL μ; omega
    have h2 : ∀ μ, 1 ≤ (L ∘ σ) μ := fun μ => h1 (σ μ)
    rw [dif_pos h2, dif_pos h1]; let : ∀ μ, NeZero (L μ) := fun μ => ⟨by have := h1 μ; omega⟩; exact rectWilsonZ_perm β σ L
  spec Lsp hL := by
    let : ∀ i, NeZero (Lsp i) := fun i => ⟨by have := hL i; omega⟩
    refine ⟨specOfKernel (sliceHaar Lsp) (wilsonSqrtKernel β hβ Lsp) (integral_kernelGram_wilsonSqrtKernel_pos β hβ Lsp), fun n hn => ?_⟩
    let : NeZero n := ⟨by omega⟩
    have h1 : ∀ μ, 1 ≤ (Fin.snoc Lsp n : Fin 4 → ℕ) μ := Fin.lastCases (by rw [Fin.snoc_last]; omega) (fun i => by rw [Fin.snoc_castSucc]; have := hL i; omega)
    rw [dif_pos h1, rectWilsonZ_eq_cyclic_trace β Lsp n]; simp_rw [← kernelGram_wilsonSqrtKernel β hβ Lsp]
    rw [cyclic_trace_eq_iteratedKernelTrace (sliceHaar Lsp) (kernelGram (sliceHaar Lsp) (wilsonSqrtKernel β hβ Lsp)) n hn,
      iteratedKernelTrace_eq_Z (sliceHaar Lsp) (wilsonSqrtKernel β hβ Lsp) (integral_kernelGram_wilsonSqrtKernel_pos β hβ Lsp) hn]

private lemma wilsonCoupledBox4D_Z (β : ℝ) (hβ : 0 ≤ β) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : (wilsonCoupledBox4D β hβ).Z L = rectWilsonZ β L := by
  have h : ∀ μ, 1 ≤ L μ := fun μ => Nat.pos_of_ne_zero (NeZero.ne (L μ))
  change (if h' : ∀ μ, 1 ≤ L μ then @rectWilsonZ β L (fun μ => ⟨by have := h' μ; omega⟩) else 1) = rectWilsonZ β L; rw [dif_pos h]

theorem wilsonCoupledBox4D_diag (β : ℝ) (hβ : 0 ≤ β) (M : ℕ) (hM : 2 ≤ M) :
    (wilsonCoupledBox4D β hβ).Z (fun _ => M) = @StatementsV3.wilsonPartitionFunction 2 M ⟨by omega⟩ β := by
  let : NeZero M := ⟨by omega⟩; let : ∀ _ : Fin 4, NeZero M := fun _ => inferInstance; rw [wilsonCoupledBox4D_Z β hβ (fun _ => M), rectWilsonZ_diag β M]

theorem wilsonCoupledBox4D_zero (L : Fin 4 → ℕ) (hL : ∀ i, 2 ≤ L i) : (wilsonCoupledBox4D 0 le_rfl).Z L = 1 := by
  let : ∀ μ, NeZero (L μ) := fun μ => ⟨by have := hL μ; omega⟩; rw [wilsonCoupledBox4D_Z 0 le_rfl L, rectWilsonZ_zero L]

/-! ### 3. Explicit Conditional Physical-Rate Theorem (`clay_complete = false`; Regime II open) -/
/-- Conditional physical-rate transfer for the exact 4D `SU(2)` Wilson transfer spectrum (`clay_complete = false`:
supplying `u₀(β_k) < 1/80` with `a_k * L₀(β_k) ≤ C_phys` along a continuum refinement sequence remains open in Regime II). -/
theorem wilson_conditional_physical_rate {β a : ℝ} (hβ : 0 ≤ β) (ha : 0 < a) {L₀ : ℕ} (hL₀ : 2 ≤ L₀)
    {u₀ θ C_phys : ℝ} (hu₀ : 0 < u₀) (hθ : 80 * u₀ ≤ θ) (hθ1 : θ < 1) (hC : 0 < C_phys) (haL : a * (L₀ : ℝ) ≤ C_phys)
    (hpurity : 1 - u₀ ≤ (wilsonCoupledBox4D β hβ).purityLast (fun _ => 2 * L₀) L₀)
    (L : Fin 3 → ℕ) (hL : ∀ i, 2 * L₀ ≤ L i) (s : PosSpectrum) (hs : ∀ n, 2 ≤ n → (wilsonCoupledBox4D β hβ).Z (Fin.snoc L n) = s.Z n) :
    0 < -Real.log θ / C_phys ∧ s.lam 1 < s.lam 0 ∧ (0 < s.lam 1 → -Real.log θ / C_phys ≤ (-Real.log (s.lam 1 / s.lam 0)) / a) := by
  have hu_lt : u₀ < 1 / 80 := (by linarith); have h80u : 0 < 80 * u₀ := (by linarith); have hθ0 : 0 < θ := (by linarith)
  have hnum : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ0 hθ1); have hL0R : (0 : ℝ) < (L₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨_, hlt, _, hgap⟩ := (wilsonCoupledBox4D β hβ).uniform_gap_4D hL₀ hu₀ hu_lt hpurity L hL s hs
  refine ⟨div_pos hnum hC, hlt, fun h1 => ?_⟩
  have hlog : -Real.log θ ≤ -Real.log (80 * u₀) := neg_le_neg (Real.log_le_log h80u hθ)
  calc -Real.log θ / C_phys ≤ -Real.log θ / (a * (L₀ : ℝ)) := div_le_div_of_nonneg_left hnum.le (mul_pos ha hL0R) haL
    _ = (-Real.log θ / (L₀ : ℝ)) / a := by rw [div_div, mul_comm (L₀ : ℝ) a]
    _ ≤ (-Real.log (80 * u₀) / (L₀ : ℝ)) / a := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog hL0R.le) ha.le
    _ ≤ (-Real.log (s.lam 1 / s.lam 0)) / a := div_le_div_of_nonneg_right (hgap h1) ha.le

/-! ### 4. Unconditional Strong-Coupling Non-Vacuity Witness (Gate K1: holds for `U(1)` too) -/
private lemma cont_rectLink {L : Fin 4 → ℕ} (x : RectSite L) (μ : Fin 4) : Continuous fun U : RectConfig L => U x μ :=
  (continuous_apply μ).comp (continuous_apply x)

lemma continuous_rectBoltz (β : ℝ) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Continuous fun U : RectConfig L => Real.exp (-rectWilsonAction β L U) :=
  Real.continuous_exp.comp (Continuous.neg (continuous_const.mul (continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun μ _ => continuous_finsetSum _ fun ν _ => continuous_const.sub
      (continuous_halfReTr.comp ((((cont_rectLink x μ).mul (cont_rectLink (rectShift x μ) ν)).mul
        (cont_rectLink (rectShift x ν) μ).inv).mul (cont_rectLink x ν).inv)))))

private lemma rectWilsonZ_bounds {β : ℝ} (hβ : 0 ≤ β) (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Real.exp (-12 * β * (Fintype.card (RectSite L) : ℝ)) ≤ rectWilsonZ β L ∧ rectWilsonZ β L ≤ 1 := by
  have hloc : ∀ (U : RectConfig L) (x : RectSite L), 0 ≤ rectLocalDensity U x ∧ rectLocalDensity U x ≤ 12 := fun U x => by
    have hpair : ∀ μ ν : Fin 4, 0 ≤ 1 - halfReTr (rectPlaq U x μ ν) ∧ 1 - halfReTr (rectPlaq U x μ ν) ≤ 2 := fun μ ν => by
      have := abs_le.mp (abs_halfReTr_le (rectPlaq U x μ ν)); constructor <;> linarith
    refine ⟨Finset.sum_nonneg fun μ _ => Finset.sum_nonneg fun ν _ => (hpair μ ν).1, ?_⟩
    calc rectLocalDensity U x ≤ ∑ μ : Fin 4, ∑ _ν ∈ Finset.univ.filter (fun ν : Fin 4 => μ < ν), (2 : ℝ) := Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => (hpair μ ν).2
      _ = ((∑ μ : Fin 4, (Finset.univ.filter (fun ν : Fin 4 => μ < ν)).card : ℕ) : ℝ) * 2 := by simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_sum, Finset.sum_mul]
      _ = 12 := by rw [show (∑ μ : Fin 4, (Finset.univ.filter (fun ν : Fin 4 => μ < ν)).card) = 6 by decide]; norm_num
  have hact : ∀ U : RectConfig L, 0 ≤ rectWilsonAction β L U ∧ rectWilsonAction β L U ≤ 12 * β * (Fintype.card (RectSite L) : ℝ) := fun U => by
    refine ⟨mul_nonneg hβ (Finset.sum_nonneg fun x _ => (hloc U x).1), ?_⟩
    have hsum : ∑ x : RectSite L, rectLocalDensity U x ≤ (Fintype.card (RectSite L) : ℝ) * 12 :=
      (Finset.sum_le_sum fun x _ => (hloc U x).2).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
    calc rectWilsonAction β L U = β * ∑ x : RectSite L, rectLocalDensity U x := rfl
      _ ≤ β * ((Fintype.card (RectSite L) : ℝ) * 12) := mul_le_mul_of_nonneg_left hsum hβ
      _ = 12 * β * (Fintype.card (RectSite L) : ℝ) := by ring
  have hint : Integrable (fun U : RectConfig L => Real.exp (-rectWilsonAction β L U)) (rectHaar L) :=
    (integrable_const ‖(⟨_, continuous_rectBoltz β L⟩ : C(RectConfig L, ℝ))‖).mono' (continuous_rectBoltz β L).aestronglyMeasurable
      (Filter.Eventually.of_forall fun U => ContinuousMap.norm_coe_le_norm ⟨_, continuous_rectBoltz β L⟩ U)
  exact ⟨by simpa only [rectWilsonZ, integral_const, probReal_univ, one_smul] using
      integral_mono (integrable_const _) hint fun U => Real.exp_le_exp.mpr (by linarith [(hact U).2]),
    by simpa only [rectWilsonZ, integral_const, probReal_univ, one_smul] using
      integral_mono hint (integrable_const (1 : ℝ)) fun U => (Real.exp_le_exp.mpr (by linarith [(hact U).1])).trans_eq Real.exp_zero⟩

/-- Unconditional strong-coupling one-box purity and uniform 4D spectral-gap non-vacuity witness (`0 ≤ β ≤ 1 / 310000`).
Gate K1 warning: this bound also holds for 4D `U(1)` (`1 / 310000 ≪ 1.01`) and does NOT address Regime II. -/
theorem wilson_strong_coupling_purity_and_gap (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 310000) :
    1 - 1 / 100 ≤ (wilsonCoupledBox4D β hβ0).purityLast (fun _ => 4) 2 ∧
      ∀ (L : Fin 3 → ℕ), (∀ i, 4 ≤ L i) → ∀ (s : PosSpectrum), (∀ n, 2 ≤ n → (wilsonCoupledBox4D β hβ0).Z (Fin.snoc L n) = s.Z n) →
        s.lam 1 / s.lam 0 ≤ (4 / 5 : ℝ) ^ (1 / 2 : ℝ) ∧ s.lam 1 < s.lam 0 := by
  have hpur : 1 - 1 / 100 ≤ (wilsonCoupledBox4D β hβ0).purityLast (fun _ => 4) 2 := by
    have h4 : (Fin.snoc (fun _ : Fin 3 => (4 : ℕ)) (2 * 2) : Fin 4 → ℕ) = fun _ : Fin 4 => 4 :=
      funext fun μ => by fin_cases μ <;> decide
    let : ∀ _ : Fin 4, NeZero (4 : ℕ) := fun _ => ⟨by omega⟩
    let : ∀ μ : Fin 4, NeZero ((Fin.snoc (fun _ : Fin 3 => (4 : ℕ)) 2 : Fin 4 → ℕ) μ) :=
      Fin.lastCases (by rw [Fin.snoc_last]; exact ⟨by omega⟩) (fun _ => by rw [Fin.snoc_castSucc]; exact ⟨by omega⟩)
    have hZ4 : Real.exp (-3072 * β) ≤ rectWilsonZ β (fun _ : Fin 4 => 4) := by
      have hcard : Fintype.card (RectSite (fun _ : Fin 4 => 4)) = 256 := by
        change Fintype.card (∀ _ : Fin 4, ZMod 4) = 256; rw [Fintype.card_pi]; simp [ZMod.card]
      have hlo := (rectWilsonZ_bounds hβ0 (fun _ : Fin 4 => 4)).1; rw [hcard] at hlo
      exact (le_of_eq (congrArg Real.exp (by rw [Nat.cast_ofNat]; ring))).trans hlo
    have hZ2 := rectWilsonZ_bounds hβ0 (Fin.snoc (fun _ : Fin 3 => (4 : ℕ)) 2)
    have hZ2_pos : 0 < rectWilsonZ β (Fin.snoc (fun _ : Fin 3 => (4 : ℕ)) 2) := (Real.exp_pos _).trans_le hZ2.1
    have hlin : 1 - 1 / 100 ≤ rectWilsonZ β (fun _ : Fin 4 => 4) := by have := Real.add_one_le_exp (-3072 * β); linarith
    have hsq : rectWilsonZ β (Fin.snoc (fun _ : Fin 3 => (4 : ℕ)) 2) ^ 2 ≤ 1 := by nlinarith [hZ2.2, hZ2_pos]
    unfold CoupledBoxData.purityLast
    rw [h4, wilsonCoupledBox4D_Z β hβ0 (fun _ : Fin 4 => 4), wilsonCoupledBox4D_Z β hβ0 (Fin.snoc (fun _ : Fin 3 => (4 : ℕ)) 2), le_div_iff₀ (sq_pos_of_pos hZ2_pos)]
    linarith [mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 1 - 1 / 100) hsq]
  refine ⟨hpur, fun L hL s hs => ?_⟩
  obtain ⟨hrat, hlt, _, _⟩ := (wilsonCoupledBox4D β hβ0).uniform_gap_4D (L₀ := 2) le_rfl (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (1 / 100 : ℝ) < 1 / 80) hpur L hL s hs
  rw [show (80 * (1 / 100 : ℝ)) = 4 / 5 by norm_num, show (1 / ((2 : ℕ) : ℝ)) = 1 / 2 by norm_num] at hrat; exact ⟨hrat, hlt⟩
end YMCentre.Spectral
