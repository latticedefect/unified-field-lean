import Vendor.Whole.Dec27.OwnTorus.Overlap
import Vendor.Whole.Dec27.OwnTorus.Blocking
import Vendor.Whole.Dec24.TransferCluster.SlicePair

/-!
# The law of two opposite time slices of one Wilson torus

Tom, 2026-12-27: "go please", to one coupling for two volumes.

* **`twoPoint`**: on a cycle of `n + 2` steps of a kernel, the points at the times `0` and `t` have the weight `K_t(x, z) K_{n+2−t}(z, x)`. (`RH.TransferCluster.hasSum_slicePair_eigen` has products of one function of each slice; here any function of the pair.)
* `law N L β`: Wilson's probability law on `(ℤ/L)⁴`; `pairLaw`: that of the slices at the times `0` and `L/2`.
* **`pair_mean`**, `pairLaw_mean`: its mean of `F` is `∬ F · jointD`, `jointD` of `Overlap.lean` for the transfer kernel.
* **`dep_le`**: if `Mixed (pairLaw) ε` then `dep ≤ ε`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.OwnTorus

open MeasureTheory Filter StatementsV3 RH.TransferOperator RH.OneBox RH.TransferCluster

section Cycle

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- One insertion in an open chain, at the step `t`. -/
theorem iterV_single (K : C(X × X, ℝ)) (B : C(X, ℝ)) : ∀ (t n : ℕ) (Ks : ℕ → C(X × X, ℝ)), 1 ≤ t → t ≤ n → Ks t = leftMul B K → (∀ k, k ≠ t → Ks k = K) → ∀ x y,
    iterV μ Ks n (x, y) = ∫ z, B z * (iter μ K (t - 1) (x, z) * iter μ K (n - t) (z, y)) ∂μ
  | 0, _, _, h, _, _, _, _, _ => absurd h (by omega)
  | _ + 1, 0, _, _, h, _, _, _, _ => absurd h (by omega)
  | 1, n + 1, Ks, _, _, h1, hk, x, y => by
    have hs : ∀ z, iterV μ (fun k => Ks (k + 1)) n (z, y) = B z * iter μ K n (z, y) := fun z => by
      cases n with
      | zero => show Ks 1 (z, y) = _; rw [h1, leftMul_apply]; rfl
      | succ n =>
        rw [iterV_succ, comp_apply, iterV_const μ K n _ fun k => hk (k + 1 + 1) (by omega)]
        show ∫ w, Ks 1 (z, w) * _ ∂μ = _
        rw [h1, show iter μ K (n + 1) (z, y) = ∫ w, K (z, w) * iter μ K n (w, y) ∂μ from rfl, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        simp only [leftMul_apply]; ring
    rw [iterV_succ, comp_apply, hk 0 (by omega)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show K (x, z) * _ = B z * (K (x, z) * iter μ K n (z, y))
    rw [hs]; ring
  | t + 2, n + 1, Ks, _, hn, h1, hk, x, y => by
    have ih := iterV_single K B (t + 1) n (fun k => Ks (k + 1)) (by omega) (by omega) h1 fun k hkt => hk (k + 1) (by omega)
    rw [iterV_succ, comp_apply, hk 0 (by omega)]
    simp only [ih]
    have hc : Continuous fun p : X × X => K (x, p.1) * (B p.2 * (iter μ K (t + 1 - 1) (p.1, p.2) * iter μ K (n - (t + 1)) (p.2, y))) :=
      (K.continuous.comp (by fun_prop)).mul ((B.continuous.comp continuous_snd).mul (((iter μ K _).continuous.comp (by fun_prop)).mul ((iter μ K _).continuous.comp (by fun_prop))))
    calc _ = ∫ w, ∫ z, K (x, w) * (B z * (iter μ K (t + 1 - 1) (w, z) * iter μ K (n - (t + 1)) (z, y))) ∂μ ∂μ :=
          integral_congr_ae (Eventually.of_forall fun w => (integral_const_mul _ _).symm)
      _ = ∫ z, ∫ w, K (x, w) * (B z * (iter μ K (t + 1 - 1) (w, z) * iter μ K (n - (t + 1)) (z, y))) ∂μ ∂μ := integral_integral_swap (cint (μ.prod μ) hc)
      _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        show ∫ w, _ ∂μ = B z * ((∫ w, K (x, w) * iter μ K t (w, z) ∂μ) * iter μ K (n + 1 - (t + 2)) (z, y))
        rw [show n + 1 - (t + 2) = n - (t + 1) by omega, ← integral_mul_const, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        show K (x, w) * (B z * (iter μ K t (w, z) * _)) = B z * (K (x, w) * iter μ K t (w, z) * _)
        ring

/-- **Two points of a cycle of `n + 2` steps.** -/
theorem twoPoint (K : C(X × X, ℝ)) (n t : ℕ) (ht : 1 ≤ t) (htn : t ≤ n + 1) (τ₀ : Fin (n + 2)) (hτ : (τ₀ : ℕ) = t) {F : X × X → ℝ} (hF : Continuous F) :
    ∫ u, F (u 0, u τ₀) * ∏ τ : Fin (n + 2), K (u τ, u (τ + 1)) ∂(Measure.pi fun _ : Fin (n + 2) => μ) =
      ∫ x, ∫ z, F (x, z) * (iter μ K (t - 1) (x, z) * iter μ K (n + 1 - t) (z, x)) ∂μ ∂μ := by
  let B : X → C(X, ℝ) := fun x => ⟨fun z => F (x, z), hF.comp (continuous_const.prodMk continuous_id)⟩
  have hpt : ∀ u : Fin (n + 2) → X, F (u 0, u τ₀) * ∏ τ : Fin (n + 2), K (u τ, u (τ + 1)) = pathV (insKer K 1 (B (u 0)) t) (n + 1) (u 0) (u 0) (Fin.tail u) := fun u => by
    rw [← prod_cyclicV, prod_insKer K 1 (B (u 0)) n t τ₀ hτ (by omega)]
    show _ = (1 : ℝ) * F (u 0, u τ₀) * _
    rw [one_mul]
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) 0).symm
  rw [← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm)]
  have e : ∀ p : X × (Fin (n + 1) → X), ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => X) 0).symm p : Fin (n + 2) → X) = Fin.cons p.1 p.2 := fun p => Fin.insertNth_zero' p.1 p.2
  simp only [e]
  have hcons : Continuous fun p : X × (Fin (n + 1) → X) => (Fin.cons p.1 p.2 : Fin (n + 2) → X) := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using continuous_fst
    · simp only [Fin.cons_succ]; exact (continuous_apply j).comp continuous_snd
  have hc : Continuous fun p : X × (Fin (n + 1) → X) => F ((Fin.cons p.1 p.2 : Fin (n + 2) → X) 0, (Fin.cons p.1 p.2 : Fin (n + 2) → X) τ₀) *
      ∏ τ : Fin (n + 2), K ((Fin.cons p.1 p.2 : Fin (n + 2) → X) τ, (Fin.cons p.1 p.2 : Fin (n + 2) → X) (τ + 1)) := by
    refine (hF.comp (((continuous_apply 0).comp hcons).prodMk ((continuous_apply τ₀).comp hcons))).mul (continuous_finsetProd _ fun τ _ => ?_)
    exact K.continuous.comp (((continuous_apply τ).comp hcons).prodMk ((continuous_apply (τ + 1)).comp hcons))
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h2 : ∀ z : Fin (n + 1) → X, F ((Fin.cons x z : Fin (n + 2) → X) 0, (Fin.cons x z : Fin (n + 2) → X) τ₀) *
      ∏ τ : Fin (n + 2), K ((Fin.cons x z : Fin (n + 2) → X) τ, (Fin.cons x z : Fin (n + 2) → X) (τ + 1)) = pathV (insKer K 1 (B x) t) (n + 1) x x z := fun z => by
    have h := hpt (Fin.cons x z)
    simpa only [Fin.cons_zero, Fin.tail_cons] using h
  show ∫ z, _ ∂_ = _
  simp only [h2]
  rw [integral_pathV]
  have h1 : (leftMul 1 K : C(X × X, ℝ)) = K := by ext ⟨a, b⟩; rw [leftMul_apply]; show (1 : ℝ) * _ = _; rw [one_mul]
  rw [iterV_single μ K (B x) t (n + 1) (insKer K 1 (B x) t) ht htn (by unfold insKer; rw [if_neg (by omega), if_pos rfl]) (fun k hk => by unfold insKer; split_ifs <;> first | exact h1 | rfl) x x]
  rfl

end Cycle

/-! ### Wilson's law -/

section Lattice

variable (N L : ℕ) [NeZero L] (β : ℝ)

/-- Wilson's probability law on `(ℤ/L)⁴`. -/
def law : Measure (LatticeConfig N L) := (latticeHaar N L).tilted fun U => -wilsonAction N L β U

theorem weight_int : Integrable (fun U => Real.exp (-wilsonAction N L β U)) (latticeHaar N L) :=
  (Real.continuous_exp.comp (wilsonAction_continuous N L β).neg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

instance law_prob : IsProbabilityMeasure (law N L β) := isProbabilityMeasure_tilted (weight_int N L β)

theorem law_mean (F : LatticeConfig N L → ℝ) : ∫ U, F U ∂(law N L β) = wilsonExpectation N L β F := by
  rw [law, integral_tilted, wilsonExpectation, wilsonPartitionFunction, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  simp only [smul_eq_mul]; ring

/-- The slices at the times `0` and `m`. -/
def pair (m : ℕ) (U : LatticeConfig N L) : SliceConfig N L × SliceConfig N L := ((slices N L U).2 0, (slices N L U).2 (m : ZMod L))

theorem pair_meas (m : ℕ) : Measurable (pair N L m) := by
  have h : Measurable fun U : LatticeConfig N L => (slices N L U).2 := measurable_snd.comp (slices N L).measurable
  exact ((measurable_pi_apply 0).comp h).prodMk ((measurable_pi_apply (m : ZMod L)).comp h)

/-- **The law of two time slices of one Wilson torus.** -/
def pairLaw (m : ℕ) : Measure (SliceConfig N L × SliceConfig N L) := (law N L β).map (pair N L m)

instance pairLaw_prob (m : ℕ) : IsProbabilityMeasure (pairLaw N L β m) := Measure.isProbabilityMeasure_map (pair_meas N L m).aemeasurable

variable {N L}

theorem trZ_wilson : trZ (sliceHaar N L) (transferKernel N L β) L = wilsonPartitionFunction N L β := by rw [trZ_eq_cyclic, ← partition_eq_cyclic]

/-- **The mean of a function of two opposite slices**, on the torus of side `L = 2m`. -/
theorem pair_mean {m : ℕ} (hL : L = 2 * m) (hm : 1 ≤ m) {F : SliceConfig N L × SliceConfig N L → ℝ} (hF : Continuous F) :
    wilsonExpectation N L β (fun U => F (pair N L m U)) = ∫ x, ∫ z, F (x, z) * jointD (sliceHaar N L) (transferKernel N L β) m x z ∂(sliceHaar N L) ∂(sliceHaar N L) := by
  obtain ⟨n, rfl⟩ : ∃ n, L = n + 2 := ⟨L - 2, by omega⟩
  have hc : Continuous fun u : ZMod (n + 2) → SliceConfig N (n + 2) => F (u 0, u (m : ZMod (n + 2))) := hF.comp ((continuous_apply _).prodMk (continuous_apply _))
  have h1 := integral_slices_mul N (n + 2) β hc
  have hv : @Fin.val (n + 2) (m : ZMod (n + 2)) = m := by
    have h := ZMod.val_natCast (n := n + 2) m
    rw [Nat.mod_eq_of_lt (by omega)] at h
    exact h
  have h2 := twoPoint (sliceHaar N (n + 2)) (transferKernel N (n + 2) β) n m hm (by omega) (m : ZMod (n + 2)) hv hF
  have h3 : wilsonExpectation N (n + 2) β (fun U => F (pair N (n + 2) m U)) =
      (∫ x, ∫ z, F (x, z) * (iter (sliceHaar N (n + 2)) (transferKernel N (n + 2) β) (m - 1) (x, z) * iter (sliceHaar N (n + 2)) (transferKernel N (n + 2) β) (n + 1 - m) (z, x)) ∂(sliceHaar N (n + 2))
        ∂(sliceHaar N (n + 2))) / wilsonPartitionFunction N (n + 2) β := by
    unfold wilsonExpectation
    congr 1
    exact h1.trans h2
  rw [h3, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show (∫ z, _ ∂_) / _ = _
  rw [← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show F (x, z) * (_ * _) / _ = F (x, z) * (_ / _)
  rw [show n + 1 - m = m - 1 by omega, RH.YmChainJoins.iter_symm _ _ (transferKernel_symm β) (m - 1) z x, ← hL, trZ_wilson, mul_div_assoc, sq]

theorem pairLaw_mean {m : ℕ} (hL : L = 2 * m) (hm : 1 ≤ m) {F : SliceConfig N L × SliceConfig N L → ℝ} (hF : Continuous F) :
    ∫ p, F p ∂(pairLaw N L β m) = ∫ x, ∫ z, F (x, z) * jointD (sliceHaar N L) (transferKernel N L β) m x z ∂(sliceHaar N L) ∂(sliceHaar N L) := by
  rw [pairLaw, integral_map (pair_meas N L m).aemeasurable hF.aestronglyMeasurable, law_mean, pair_mean β hL hm hF]

theorem sign_aux {a δ : ℝ} (hδ : 0 < δ) : |a| ≤ a / Real.sqrt (a ^ 2 + δ ^ 2) * a + δ := by
  have hs : 0 < Real.sqrt (a ^ 2 + δ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hle : Real.sqrt (a ^ 2 + δ ^ 2) ≤ |a| + δ := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [sq_abs a, abs_nonneg a]⟩
  have e : a / Real.sqrt (a ^ 2 + δ ^ 2) * a = |a| ^ 2 / Real.sqrt (a ^ 2 + δ ^ 2) := by rw [sq_abs]; ring
  rw [e, ← sub_le_iff_le_add, le_div_iff₀ hs]
  rcases le_total (|a|) δ with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.le).trans (sq_nonneg _)
  · calc (|a| - δ) * Real.sqrt (a ^ 2 + δ ^ 2) ≤ (|a| - δ) * (|a| + δ) := mul_le_mul_of_nonneg_left hle (by linarith)
      _ ≤ _ := by nlinarith [sq_nonneg δ]

/-- **The `L¹` dependence of the two slices from the test functions.** -/
theorem dep_le {m : ℕ} (hL : L = 2 * m) (hm : 1 ≤ m) {ε : ℝ} (h : Mixed (pairLaw N L β m) ε) : dep (sliceHaar N L) (transferKernel N L β) m ≤ ε := by
  set μ := sliceHaar N L with hμ
  set K := transferKernel N L β with hKd
  have hK0 : ∀ x y, 0 < K (x, y) := transferKernel_pos β
  have hK : ∀ x y, K (x, y) = K (y, x) := transferKernel_symm β
  have cj := cont_jointD μ K m
  have cρ := cont_margD μ K m
  -- the means of functions of one slice
  have e1 : ∀ g : SliceConfig N L → ℝ, Continuous g → ∫ x, g x ∂((pairLaw N L β m).map Prod.fst) = ∫ x, g x * margD μ K m x ∂μ := fun g hg => by
    rw [integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable, pairLaw_mean β hL hm (F := fun p => g p.1) (hg.comp continuous_fst)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ∫ z, g x * _ ∂μ = _
    rw [integral_const_mul, jointD_int μ hK m hm]
  have e2 : ∀ g : SliceConfig N L → ℝ, Continuous g → ∫ z, g z ∂((pairLaw N L β m).map Prod.snd) = ∫ z, g z * margD μ K m z ∂μ := fun g hg => by
    have hc : Continuous fun p : SliceConfig N L × SliceConfig N L => g p.2 * jointD μ K m p.1 p.2 := (hg.comp continuous_snd).mul cj
    rw [integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable, pairLaw_mean β hL hm (F := fun p => g p.2) (hg.comp continuous_snd)]
    refine (integral_integral_swap (f := fun x z => g z * jointD μ K m x z) (cint (μ.prod μ) hc)).trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    show ∫ x, g z * jointD μ K m x z ∂μ = _
    rw [integral_const_mul]
    simp only [jointD_symm μ hK m _ z]
    rw [jointD_int μ hK m hm]
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  -- a continuous stand-in for the sign
  let k : SliceConfig N L × SliceConfig N L → ℝ := fun p => jointD μ K m p.1 p.2 - margD μ K m p.1 * margD μ K m p.2
  have ck : Continuous k := cj.sub ((cρ.comp continuous_fst).mul (cρ.comp continuous_snd))
  have hs : ∀ p, 0 < Real.sqrt (k p ^ 2 + δ ^ 2) := fun p => Real.sqrt_pos.2 (by positivity)
  let f : SliceConfig N L × SliceConfig N L → ℝ := fun p => k p / Real.sqrt (k p ^ 2 + δ ^ 2)
  have cf : Continuous f := ck.div ((ck.pow 2).add continuous_const).sqrt fun p => (hs p).ne'
  have hkf : ∀ p, |k p| ≤ Real.sqrt (k p ^ 2 + δ ^ 2) := fun p => by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
  have f1 : ∀ p, |f p| ≤ 1 := fun p => by
    show |k p / _| ≤ 1
    rw [abs_div, abs_of_pos (hs p), div_le_one (hs p)]; exact hkf p
  have f2 : ∀ p, |k p| ≤ f p * k p + δ := fun p => sign_aux hδ
  have hmix := h f cf.measurable f1
  have cin : Continuous fun x => ∫ z, f (x, z) * margD μ K m z ∂μ := cont_inner μ (f := fun p => f p * margD μ K m p.2) (cf.mul (cρ.comp continuous_snd))
  have e3 : ∫ x, ∫ z, f (x, z) ∂((pairLaw N L β m).map Prod.snd) ∂((pairLaw N L β m).map Prod.fst) = ∫ x, ∫ z, f (x, z) * (margD μ K m x * margD μ K m z) ∂μ ∂μ := by
    have h1 : ∀ x, ∫ z, f (x, z) ∂((pairLaw N L β m).map Prod.snd) = ∫ z, f (x, z) * margD μ K m z ∂μ := fun x => e2 _ (cf.comp (continuous_const.prodMk continuous_id))
    simp only [h1]
    rw [e1 _ cin]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show (∫ z, _ ∂μ) * _ = _
    rw [← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun z => by show f (x, z) * _ * _ = _; ring)
  rw [pairLaw_mean β hL hm cf, e3] at hmix
  have cA : Continuous fun p : SliceConfig N L × SliceConfig N L => f p * jointD μ K m p.1 p.2 := cf.mul cj
  have cB : Continuous fun p : SliceConfig N L × SliceConfig N L => f p * (margD μ K m p.1 * margD μ K m p.2) := cf.mul ((cρ.comp continuous_fst).mul (cρ.comp continuous_snd))
  have cC : Continuous fun p : SliceConfig N L × SliceConfig N L => f p * k p := cf.mul ck
  have sub : ∫ x, ∫ z, f (x, z) * k (x, z) ∂μ ∂μ = (∫ x, ∫ z, f (x, z) * jointD μ K m x z ∂μ ∂μ) - ∫ x, ∫ z, f (x, z) * (margD μ K m x * margD μ K m z) ∂μ ∂μ := by
    rw [← integral_sub (cint μ (cont_inner μ cA)) (cint μ (cont_inner μ cB))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ∫ z, f (x, z) * k (x, z) ∂μ = (∫ z, f (x, z) * jointD μ K m x z ∂μ) - ∫ z, f (x, z) * (margD μ K m x * margD μ K m z) ∂μ
    have i1 : Integrable (fun z => f (x, z) * jointD μ K m x z) μ := cint μ (cA.comp (continuous_const.prodMk continuous_id))
    have i2 : Integrable (fun z => f (x, z) * (margD μ K m x * margD μ K m z)) μ := cint μ (cB.comp (continuous_const.prodMk continuous_id))
    rw [← integral_sub i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun z => by show f (x, z) * (_ - _) = f (x, z) * _ - f (x, z) * _; ring)
  rw [← sub] at hmix
  calc dep μ K m ≤ ∫ x, ∫ z, (f (x, z) * k (x, z) + δ) ∂μ ∂μ := by
        refine integral_mono (cint μ (cont_inner μ (cont_gap μ K m))) (cint μ (cont_inner μ (cC.add continuous_const))) fun x => ?_
        exact integral_mono (cint μ ((cont_gap μ K m).comp (continuous_const.prodMk continuous_id))) (cint μ ((cC.add continuous_const).comp (continuous_const.prodMk continuous_id))) fun z => f2 (x, z)
    _ = (∫ x, ∫ z, f (x, z) * k (x, z) ∂μ ∂μ) + δ := by
        have h1 : ∀ x, ∫ z, (f (x, z) * k (x, z) + δ) ∂μ = (∫ z, f (x, z) * k (x, z) ∂μ) + δ := fun x => by
          have i1 : Integrable (fun z => f (x, z) * k (x, z)) μ := cint μ (cC.comp (continuous_const.prodMk continuous_id))
          rw [integral_add i1 (integrable_const _)]; simp
        simp only [h1]
        have i2 : Integrable (fun x => ∫ z, f (x, z) * k (x, z) ∂μ) μ := cint μ (cont_inner μ cC)
        rw [integral_add i2 (integrable_const _)]; simp
    _ ≤ ε + δ := by linarith [(abs_le.1 hmix).2]

end Lattice

end RH.OwnTorus

end
