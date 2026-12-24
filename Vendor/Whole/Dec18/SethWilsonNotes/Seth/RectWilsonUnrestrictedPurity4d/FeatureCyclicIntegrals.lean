import Vendor.Whole.Dec18.SethWilsonNotes.Seth.RectWilsonUnrestrictedPurity4d.FeatureKernelOp
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Constructions.Pi
set_option autoImplicit false
set_option relaxedAutoImplicit false
/-! # Cyclic Trace, One-Slice, and Two-Slice Kernel Path-Integral Reductions
Pure-Mathlib reductions of periodic cyclic products on `(ZMod n → Ω, μ^{⊗n})` to iterated
continuous kernels `fKernelPow μ K` for all `n ≥ 2` and `1 ≤ t < n`. -/
noncomputable section
open MeasureTheory
namespace YMCentre.Unrestricted

lemma uContinuousMap_prod_sm {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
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
      (mem := fun _ hx => by rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩; exact (a.continuous.measurable.comp measurable_fst).stronglyMeasurable; exact (b.continuous.measurable.comp measurable_snd).stronglyMeasurable)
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

private lemma uMeasurable_snoc_prod {Ω : Type*} [MeasurableSpace Ω] {k : ℕ} (i : Fin (k + 1)) :
    Measurable fun p : Ω × (Fin k → Ω) => (Fin.snoc p.2 p.1 : Fin (k + 1) → Ω) i :=
  Fin.lastCases (by simp only [Fin.snoc_last]; exact measurable_fst) (fun j => by simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_snd) i

lemma uChain_integral {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : C(Ω × Ω, ℝ)) (hKsm : StronglyMeasurable (K : Ω × Ω → ℝ)) :
    ∀ (m : ℕ) (x y : Ω), ∫ s : Fin m → Ω, ∏ i : Fin (m + 1), K ((Fin.cons x s : Fin (m + 1) → Ω) i, (Fin.snoc s y : Fin (m + 1) → Ω) i) ∂(Measure.pi fun _ => μ) = fKernelPow μ K m (x, y) := by
  intro m; induction m with
  | zero =>
    intro x y; have h0 : ∀ s : Fin 0 → Ω, ∏ i : Fin 1, K ((Fin.cons x s : Fin 1 → Ω) i, (Fin.snoc s y : Fin 1 → Ω) i) = K (x, y) := fun s => by rw [Fin.prod_univ_one, Fin.cons_zero, Fin.snoc_zero]
    simp only [h0, integral_const, probReal_univ, one_smul, fKernelPow_zero]
  | succ m ih =>
    intro x y
    have he : ∀ p : Ω × (Fin m → Ω), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Ω) (Fin.last m)).symm p = (Fin.snoc p.2 p.1 : Fin (m + 1) → Ω) := fun p => Fin.insertNth_last' p.1 p.2
    have hstep : ∀ p : Ω × (Fin m → Ω), ∏ i : Fin (m + 2), K ((Fin.cons x (Fin.snoc p.2 p.1 : Fin (m + 1) → Ω) : Fin (m + 2) → Ω) i, (Fin.snoc (Fin.snoc p.2 p.1 : Fin (m + 1) → Ω) y : Fin (m + 2) → Ω) i) =
        (∏ i : Fin (m + 1), K ((Fin.cons x p.2 : Fin (m + 1) → Ω) i, (Fin.snoc p.2 p.1 : Fin (m + 1) → Ω) i)) * K (p.1, y) := fun p => by
      rw [Fin.prod_univ_castSucc, Fin.snoc_last, show Fin.last (m + 1) = (Fin.last m).succ from Fin.ext rfl, Fin.cons_succ, Fin.snoc_last]
      congr 1; refine Finset.prod_congr rfl fun i _ => ?_; rw [Fin.snoc_castSucc]; congr 1; refine congrArg₂ Prod.mk ?_ rfl
      refine Fin.cases (by rw [show (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) from Fin.ext rfl, Fin.cons_zero, Fin.cons_zero])
        (fun j => by rw [show j.succ.castSucc = j.castSucc.succ from Fin.ext rfl, Fin.cons_succ, Fin.snoc_castSucc, Fin.cons_succ]) i
    have hcons : ∀ i : Fin (m + 1), Measurable fun p : Ω × (Fin m → Ω) => (Fin.cons x p.2 : Fin (m + 1) → Ω) i := fun i =>
      Fin.cases (by simp only [Fin.cons_zero]; exact measurable_const) (fun j => by simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd) i
    have hint : Integrable (fun p : Ω × (Fin m → Ω) => (∏ i : Fin (m + 1), K ((Fin.cons x p.2 : Fin (m + 1) → Ω) i, (Fin.snoc p.2 p.1 : Fin (m + 1) → Ω) i)) * K (p.1, y)) (μ.prod (Measure.pi fun _ : Fin m => μ)) :=
      (integrable_const (‖K‖ ^ (m + 1) * ‖K‖)).mono'
        ((Finset.stronglyMeasurable_fun_prod _ fun i _ => hKsm.comp_measurable ((hcons i).prodMk (uMeasurable_snoc_prod i))).mul (hKsm.comp_measurable (measurable_fst.prodMk measurable_const))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by rw [norm_mul, norm_prod]; exact mul_le_mul ((Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ContinuousMap.norm_coe_le_norm K _).trans_eq (by simp)) (ContinuousMap.norm_coe_le_norm K _) (norm_nonneg _) (pow_nonneg (norm_nonneg K) _))
    rw [← ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) (Fin.last m)).symm).integral_comp']
    simp_rw [he, hstep]; rw [integral_prod _ hint]; simp_rw [integral_mul_const, ih x]; rfl

private lemma uZmod_finEquiv_val {n : ℕ} [NeZero n] : ∀ k : Fin n, (ZMod.finEquiv n k).val = k.1 := by
  cases n with | zero => intro k; exact k.elim0 | succ _ => intro _; rfl

theorem uCyclic_oneSlice_integral {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : C(Ω × Ω, ℝ)) (f : C(Ω, ℝ)) (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∫ s : ZMod n → Ω, f (s 0) * ∏ t : ZMod n, K (s t, s (t + 1)) ∂(Measure.pi fun _ => μ) =
      ∫ x, f x * fKernelPow μ K (n - 1) (x, x) ∂μ := by
  let m := n - 2; have hm : m + 2 = n := by omega
  let e : Fin (m + 2) ≃ ZMod n := (finCongr hm).trans (ZMod.finEquiv n).toEquiv
  have hval : ∀ i : Fin (m + 2), (e i).val = i.1 := fun i => uZmod_finEquiv_val (finCongr hm i)
  have h1val : (1 : ZMod n).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have he_zero : e 0 = 0 := ZMod.val_injective n (by rw [hval, Fin.val_zero, ZMod.val_zero])
  have hadd_cast : ∀ j : Fin (m + 1), e j.castSucc + 1 = e j.succ := fun j => ZMod.val_injective n (by rw [ZMod.val_add, hval, hval, h1val, Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt (by have := j.2; omega)])
  have hadd_last : e (Fin.last (m + 1)) + 1 = e 0 := ZMod.val_injective n (by rw [ZMod.val_add, hval, hval, h1val, Fin.val_last, Fin.val_zero, show m + 1 + 1 = n by omega, Nat.mod_self])
  have hKsm : StronglyMeasurable (K : Ω × Ω → ℝ) := uContinuousMap_prod_sm K
  have he0 : ∀ p : Ω × (Fin (m + 1) → Ω), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => Ω) 0).symm p = Fin.cons p.1 p.2 := fun p => Fin.insertNth_zero' p.1 p.2
  have hprod : ∀ p : Ω × (Fin (m + 1) → Ω),
      f (MeasurableEquiv.piCongrLeft (fun _ : ZMod n => Ω) e (Fin.cons p.1 p.2) 0) *
        ∏ t : ZMod n, K (MeasurableEquiv.piCongrLeft (fun _ : ZMod n => Ω) e (Fin.cons p.1 p.2) t, MeasurableEquiv.piCongrLeft (fun _ : ZMod n => Ω) e (Fin.cons p.1 p.2) (t + 1)) =
        f p.1 * ∏ i : Fin (m + 2), K ((Fin.cons p.1 p.2 : Fin (m + 2) → Ω) i, (Fin.snoc p.2 p.1 : Fin (m + 2) → Ω) i) := fun p => by
    congr 1
    · rw [← he_zero, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Fin.cons_zero]
    · rw [← e.prod_comp]; refine Finset.prod_congr rfl fun i _ => ?_
      congr 1; refine congrArg₂ Prod.mk (by rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]) ?_
      refine Fin.lastCases (by rw [hadd_last, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Fin.cons_zero, Fin.snoc_last])
        (fun j => by rw [hadd_cast, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Fin.cons_succ, Fin.snoc_castSucc]) i
  have hcons : ∀ i : Fin (m + 2), Measurable fun p : Ω × (Fin (m + 1) → Ω) => (Fin.cons p.1 p.2 : Fin (m + 2) → Ω) i := fun i =>
    Fin.cases (by simp only [Fin.cons_zero]; exact measurable_fst) (fun j => by simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd) i
  have hint : Integrable (fun p : Ω × (Fin (m + 1) → Ω) => f p.1 * ∏ i : Fin (m + 2), K ((Fin.cons p.1 p.2 : Fin (m + 2) → Ω) i, (Fin.snoc p.2 p.1 : Fin (m + 2) → Ω) i)) (μ.prod (Measure.pi fun _ : Fin (m + 1) => μ)) :=
    (integrable_const (‖f‖ * ‖K‖ ^ (m + 2))).mono'
      ((f.continuous.measurable.comp measurable_fst).stronglyMeasurable.mul (Finset.stronglyMeasurable_fun_prod _ fun i _ => hKsm.comp_measurable ((hcons i).prodMk (uMeasurable_snoc_prod i)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by rw [norm_mul, norm_prod]; exact mul_le_mul (ContinuousMap.norm_coe_le_norm f _) ((Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => ContinuousMap.norm_coe_le_norm K _).trans_eq (by simp)) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (norm_nonneg f))
  rw [← (measurePreserving_piCongrLeft (fun _ : ZMod n => μ) e).integral_comp', ← ((measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => μ) 0).symm).integral_comp']
  simp_rw [he0, hprod]; rw [integral_prod _ hint]; simp_rw [integral_const_mul, uChain_integral μ K hKsm (m + 1), show m + 1 = n - 1 by omega]

theorem uCyclic_trace_eq_fIteratedTrace {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : C(Ω × Ω, ℝ)) (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    ∫ s : ZMod n → Ω, ∏ t : ZMod n, K (s t, s (t + 1)) ∂(Measure.pi fun _ => μ) = fIteratedTrace μ K n := by
  simpa only [fIteratedTrace, ContinuousMap.one_apply, one_mul] using uCyclic_oneSlice_integral μ K 1 n hn

theorem uCyclic_twoSlice_integral {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (K : C(Ω × Ω, ℝ)) (f g : C(Ω, ℝ)) {n t : ℕ} [NeZero n] (ht1 : 1 ≤ t) (htn : t < n) :
    ∫ s : ZMod n → Ω, f (s 0) * g (s (t : ZMod n)) * ∏ τ : ZMod n, K (s τ, s (τ + 1)) ∂(Measure.pi fun _ => μ) =
      ∫ x, ∫ y, f x * g y * fKernelPow μ K (t - 1) (x, y) * fKernelPow μ K (n - t - 1) (y, x) ∂μ ∂μ := by
  let a := t - 1; let b := n - t - 1; have hab : (a + 1) + (b + 1) = n := by omega
  let e : Fin (a + 1) ⊕ Fin (b + 1) ≃ ZMod n := (finSumFinEquiv.trans (finCongr hab)).trans (ZMod.finEquiv n).toEquiv
  have hvl : ∀ i : Fin (a + 1), (e (.inl i)).val = i.1 := fun i => uZmod_finEquiv_val (finCongr hab (finSumFinEquiv (.inl i)))
  have hvr : ∀ j : Fin (b + 1), (e (.inr j)).val = (a + 1) + j.1 := fun j => uZmod_finEquiv_val (finCongr hab (finSumFinEquiv (.inr j)))
  have h1val : (1 : ZMod n).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have he0 : e (.inl 0) = 0 := ZMod.val_injective n (by rw [hvl, Fin.val_zero, ZMod.val_zero])
  have het : e (.inr 0) = (t : ZMod n) := ZMod.val_injective n (by rw [hvr, Fin.val_zero, add_zero, ZMod.val_natCast, Nat.mod_eq_of_lt htn]; omega)
  have hlc : ∀ i : Fin a, e (.inl i.castSucc) + 1 = e (.inl i.succ) := fun i => ZMod.val_injective n (by rw [ZMod.val_add, hvl, hvl, h1val, Fin.val_castSucc, Fin.val_succ, Nat.mod_eq_of_lt (by have := i.2; omega)])
  have hll : e (.inl (Fin.last a)) + 1 = e (.inr 0) := ZMod.val_injective n (by rw [ZMod.val_add, hvl, hvr, h1val, Fin.val_last, Fin.val_zero, add_zero, Nat.mod_eq_of_lt (by omega)])
  have hrc : ∀ j : Fin b, e (.inr j.castSucc) + 1 = e (.inr j.succ) := fun j => ZMod.val_injective n (by rw [ZMod.val_add, hvr, hvr, h1val, Fin.val_castSucc, Fin.val_succ, add_assoc, Nat.mod_eq_of_lt (by have := j.2; omega)])
  have hrl : e (.inr (Fin.last b)) + 1 = e (.inl 0) := ZMod.val_injective n (by rw [ZMod.val_add, hvr, hvl, h1val, Fin.val_last, Fin.val_zero, show (a + 1) + b + 1 = n by omega, Nat.mod_self])
  let μa : Measure (Fin a → Ω) := Measure.pi fun _ => μ; let μb : Measure (Fin b → Ω) := Measure.pi fun _ => μ
  let eA := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (a + 1) => Ω) 0).symm
  let eB := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (b + 1) => Ω) 0).symm
  let eTot : ((Ω × (Fin a → Ω)) × (Ω × (Fin b → Ω))) ≃ᵐ (ZMod n → Ω) :=
    ((eA.prodCongr eB).trans (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin (a + 1) ⊕ Fin (b + 1) => Ω)).symm).trans (MeasurableEquiv.piCongrLeft (fun _ : ZMod n => Ω) e)
  have hMP : MeasurePreserving eTot ((μ.prod μa).prod (μ.prod μb)) (Measure.pi fun _ => μ) :=
    (measurePreserving_piCongrLeft (fun _ : ZMod n => μ) e).comp ((measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin (a + 1) ⊕ Fin (b + 1) => μ)).comp
      ((measurePreserving_piFinSuccAbove (fun _ : Fin (a + 1) => μ) 0).symm.prod (measurePreserving_piFinSuccAbove (fun _ : Fin (b + 1) => μ) 0).symm))
  have heA : ∀ p : Ω × (Fin a → Ω), eA p = Fin.cons p.1 p.2 := fun p => Fin.insertNth_zero' p.1 p.2
  have heB : ∀ q : Ω × (Fin b → Ω), eB q = Fin.cons q.1 q.2 := fun q => Fin.insertNth_zero' q.1 q.2
  have heTot_l : ∀ p q (i : Fin (a + 1)), eTot (p, q) (e (.inl i)) = (Fin.cons p.1 p.2 : Fin (a + 1) → Ω) i := fun p q i => by
    change Equiv.piCongrLeft (fun _ : ZMod n => Ω) e ((Equiv.sumPiEquivProdPi (fun _ : Fin (a + 1) ⊕ Fin (b + 1) => Ω)).symm (eA p, eB q)) (e (.inl i)) = _; rw [Equiv.piCongrLeft_apply_apply]; exact congrFun (heA p) i
  have heTot_r : ∀ p q (j : Fin (b + 1)), eTot (p, q) (e (.inr j)) = (Fin.cons q.1 q.2 : Fin (b + 1) → Ω) j := fun p q j => by
    change Equiv.piCongrLeft (fun _ : ZMod n => Ω) e ((Equiv.sumPiEquivProdPi (fun _ : Fin (a + 1) ⊕ Fin (b + 1) => Ω)).symm (eA p, eB q)) (e (.inr j)) = _; rw [Equiv.piCongrLeft_apply_apply]; exact congrFun (heB q) j
  let cA : Ω → Ω → (Fin a → Ω) → ℝ := fun x y u => ∏ i : Fin (a + 1), K ((Fin.cons x u : Fin (a + 1) → Ω) i, (Fin.snoc u y : Fin (a + 1) → Ω) i)
  let cB : Ω → Ω → (Fin b → Ω) → ℝ := fun y x v => ∏ j : Fin (b + 1), K ((Fin.cons y v : Fin (b + 1) → Ω) j, (Fin.snoc v x : Fin (b + 1) → Ω) j)
  have hrew : ∀ pq : (Ω × (Fin a → Ω)) × (Ω × (Fin b → Ω)),
      f (eTot pq 0) * g (eTot pq (t : ZMod n)) * ∏ τ : ZMod n, K (eTot pq τ, eTot pq (τ + 1)) = f pq.1.1 * g pq.2.1 * cA pq.1.1 pq.2.1 pq.1.2 * cB pq.2.1 pq.1.1 pq.2.2 := fun ⟨p, q⟩ => by
    rw [← he0, ← het, heTot_l, heTot_r, Fin.cons_zero, Fin.cons_zero, ← e.prod_comp, Fintype.prod_sum_type, mul_assoc (f p.1 * g q.1)]; congr 1; congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_; rw [heTot_l]; congr 1; refine congrArg₂ Prod.mk rfl ?_
      refine Fin.lastCases (by rw [hll, heTot_r, Fin.cons_zero, Fin.snoc_last]) (fun i' => by rw [hlc, heTot_l, Fin.cons_succ, Fin.snoc_castSucc]) i
    · refine Finset.prod_congr rfl fun j _ => ?_; rw [heTot_r]; congr 1; refine congrArg₂ Prod.mk rfl ?_
      refine Fin.lastCases (by rw [hrl, heTot_l, Fin.cons_zero, Fin.snoc_last]) (fun j' => by rw [hrc, heTot_r, Fin.cons_succ, Fin.snoc_castSucc]) j
  have hKsm : StronglyMeasurable (K : Ω × Ω → ℝ) := uContinuousMap_prod_sm K
  have hconsA : ∀ i : Fin (a + 1), Measurable fun p : Ω × (Fin a → Ω) => (Fin.cons p.1 p.2 : Fin (a + 1) → Ω) i := fun i => Fin.cases (by simp only [Fin.cons_zero]; exact measurable_fst) (fun k => by simp only [Fin.cons_succ]; exact (measurable_pi_apply k).comp measurable_snd) i
  have hconsB : ∀ j : Fin (b + 1), Measurable fun q : Ω × (Fin b → Ω) => (Fin.cons q.1 q.2 : Fin (b + 1) → Ω) j := fun j => Fin.cases (by simp only [Fin.cons_zero]; exact measurable_fst) (fun k => by simp only [Fin.cons_succ]; exact (measurable_pi_apply k).comp measurable_snd) j
  have hcA_sm : StronglyMeasurable fun pq : (Ω × (Fin a → Ω)) × (Ω × (Fin b → Ω)) => cA pq.1.1 pq.2.1 pq.1.2 :=
    Finset.stronglyMeasurable_fun_prod _ fun i _ => hKsm.comp_measurable (((hconsA i).comp measurable_fst).prodMk ((uMeasurable_snoc_prod i).comp ((measurable_fst.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))))
  have hcB_sm : StronglyMeasurable fun pq : (Ω × (Fin a → Ω)) × (Ω × (Fin b → Ω)) => cB pq.2.1 pq.1.1 pq.2.2 :=
    Finset.stronglyMeasurable_fun_prod _ fun j _ => hKsm.comp_measurable (((hconsB j).comp measurable_snd).prodMk ((uMeasurable_snoc_prod j).comp ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))))
  have hInt : Integrable (fun pq : (Ω × (Fin a → Ω)) × (Ω × (Fin b → Ω)) => f pq.1.1 * g pq.2.1 * cA pq.1.1 pq.2.1 pq.1.2 * cB pq.2.1 pq.1.1 pq.2.2) ((μ.prod μa).prod (μ.prod μb)) :=
    (integrable_const (‖f‖ * ‖g‖ * ‖K‖ ^ (a + 1) * ‖K‖ ^ (b + 1))).mono'
      ((((f.continuous.measurable.comp (measurable_fst.comp measurable_fst)).stronglyMeasurable.mul (g.continuous.measurable.comp (measurable_fst.comp measurable_snd)).stronglyMeasurable).mul hcA_sm).mul hcB_sm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun pq => by
        have hA : ‖cA pq.1.1 pq.2.1 pq.1.2‖ ≤ ‖K‖ ^ (a + 1) := by rw [norm_prod]; exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => ContinuousMap.norm_coe_le_norm K _).trans_eq (by simp)
        have hB : ‖cB pq.2.1 pq.1.1 pq.2.2‖ ≤ ‖K‖ ^ (b + 1) := by rw [norm_prod]; exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => ContinuousMap.norm_coe_le_norm K _).trans_eq (by simp)
        rw [norm_mul, norm_mul, norm_mul]; exact mul_le_mul (mul_le_mul (mul_le_mul (ContinuousMap.norm_coe_le_norm f _) (ContinuousMap.norm_coe_le_norm g _) (norm_nonneg _) (norm_nonneg f)) hA (norm_nonneg _) (by positivity)) hB (norm_nonneg _) (by positivity))
  have hInt_p : ∀ p : Ω × (Fin a → Ω), Integrable (fun q : Ω × (Fin b → Ω) => f p.1 * g q.1 * cA p.1 q.1 p.2 * cB q.1 p.1 q.2) (μ.prod μb) := fun p =>
    (integrable_const (‖f‖ * ‖g‖ * ‖K‖ ^ (a + 1) * ‖K‖ ^ (b + 1))).mono'
      ((((stronglyMeasurable_const.mul (g.continuous.measurable.comp measurable_fst).stronglyMeasurable).mul (hcA_sm.comp_measurable (measurable_const.prodMk measurable_id))).mul (hcB_sm.comp_measurable (measurable_const.prodMk measurable_id)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => by
        have hA : ‖cA p.1 q.1 p.2‖ ≤ ‖K‖ ^ (a + 1) := by rw [norm_prod]; exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => ContinuousMap.norm_coe_le_norm K _).trans_eq (by simp)
        have hB : ‖cB q.1 p.1 q.2‖ ≤ ‖K‖ ^ (b + 1) := by rw [norm_prod]; exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => ContinuousMap.norm_coe_le_norm K _).trans_eq (by simp)
        rw [norm_mul, norm_mul, norm_mul]; exact mul_le_mul (mul_le_mul (mul_le_mul (ContinuousMap.norm_coe_le_norm f _) (ContinuousMap.norm_coe_le_norm g _) (norm_nonneg _) (norm_nonneg f)) hA (norm_nonneg _) (by positivity)) hB (norm_nonneg _) (by positivity))
  have hInt_x : ∀ x : Ω, Integrable (Function.uncurry fun (u : Fin a → Ω) (y : Ω) => f x * g y * cA x y u * fKernelPow μ K b (y, x)) (μa.prod μ) := fun x =>
    (integrable_const (‖f‖ * ‖g‖ * ‖K‖ ^ (a + 1) * ‖fKernelPow μ K b‖)).mono'
      ((((stronglyMeasurable_const.mul (g.continuous.measurable.comp measurable_snd).stronglyMeasurable).mul
        (Finset.stronglyMeasurable_fun_prod _ fun i _ => hKsm.comp_measurable (((hconsA i).comp (measurable_const.prodMk measurable_fst)).prodMk ((uMeasurable_snoc_prod i).comp (measurable_snd.prodMk measurable_fst))))).mul
        ((uContinuousMap_prod_sm (fKernelPow μ K b)).comp_measurable (measurable_snd.prodMk measurable_const)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun uy => by
        have hA : ‖cA x uy.2 uy.1‖ ≤ ‖K‖ ^ (a + 1) := by rw [norm_prod]; exact (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => ContinuousMap.norm_coe_le_norm K _).trans_eq (by simp)
        dsimp only [Function.uncurry]; rw [norm_mul, norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul (mul_le_mul (ContinuousMap.norm_coe_le_norm f _) (ContinuousMap.norm_coe_le_norm g _) (norm_nonneg _) (norm_nonneg f)) hA (norm_nonneg _) (by positivity)) (ContinuousMap.norm_coe_le_norm _ _) (norm_nonneg _) (by positivity))
  rw [← hMP.integral_comp']; simp_rw [hrew]; rw [integral_prod _ hInt]
  have hstep1 : ∀ p : Ω × (Fin a → Ω), ∫ q : Ω × (Fin b → Ω), f p.1 * g q.1 * cA p.1 q.1 p.2 * cB q.1 p.1 q.2 ∂(μ.prod μb) =
      ∫ y, f p.1 * g y * cA p.1 y p.2 * fKernelPow μ K b (y, p.1) ∂μ := fun p => by
    rw [integral_prod _ (hInt_p p)]; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_); dsimp only; rw [integral_const_mul, uChain_integral μ K hKsm b y p.1]
  simp_rw [hstep1]
  have hInt_mid : Integrable (fun p : Ω × (Fin a → Ω) => ∫ y, f p.1 * g y * cA p.1 y p.2 * fKernelPow μ K b (y, p.1) ∂μ) (μ.prod μa) := by
    have := hInt.integral_prod_left; simpa only [hstep1] using this
  rw [integral_prod _ hInt_mid]; refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only; rw [integral_integral_swap (hInt_x x)]; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only; rw [integral_mul_const, integral_const_mul, uChain_integral μ K hKsm a x y]
end YMCentre.Unrestricted
