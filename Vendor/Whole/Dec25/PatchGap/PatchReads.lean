import Vendor.Whole.Dec25.PatchGap.FourLinks
import Vendor.Whole.Dec25.PatchGap.PatchDecay
import Vendor.Whole.Dec25.PatchGap.TwoSpin

/-!
# From two links to the loss of a patch, on any weight

`ρ > 0` a continuous weight on `I → G` and `e : ι → I` the links of a patch.

* `rd ρ e`: for `A ⊆ ι` the closed subspace of the functions that read, of the links of the patch, only those of `A`.
* `avL l`: the plain average over a list of links. **`pair_of_cor2`**: if for every configuration the weight averaged over the other links of
  the patch has the correlation bound `Cor2` in the two links `i`, `j`, then the functions of `A ∪ {i}` with mean zero given `A` and the
  functions of `A ∪ {j}` have it in `L²`.
* **`patchLoss_of_poincare`**: `(1 - δ) ‖x - Q_∅ x‖² ≤ ∑ ‖x - Q_{i^c} x‖²` gives `PatchLoss`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.PatchGap

open MeasureTheory Function Finset R35.Block RH.SpectralWeight RH.TransferOperator
open scoped InnerProductSpace

variable {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν] {I : Type*} [Fintype I] [DecidableEq I] (ρ : Wt G I)

/-! ## Averages over a list of links -/

/-- The plain average over the links of a list. -/
def avL : List I → C(I → G, ℝ) → C(I → G, ℝ)
  | [], f => f
  | s :: l, f => av ν s (avL l f)

theorem avL_keeps {s : I} : ∀ (l : List I) {f : C(I → G, ℝ)}, Free s f → Free s (avL ν l f)
  | [], _, h => h
  | _ :: l, _, h => av_keeps ν (avL_keeps l h)

theorem avL_free {s : I} : ∀ (l : List I) (f : C(I → G, ℝ)), s ∈ l → Free s (avL ν l f)
  | t :: l, f, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact av_free ν _ _
    · exact av_keeps ν (avL_free l f h)

theorem avL_pos (l : List I) {f : C(I → G, ℝ)} (hf : ∀ z, 0 < f z) : ∀ z, 0 < avL ν l f z := by
  induction l with
  | nil => exact hf
  | cons s l ih => exact fun z => int_pos ν ((avL ν l f).continuous.comp (cont_update s z)) fun _ => ih _

theorem pull_av {s : I} {φ : C(I → G, ℝ)} (h : Free s φ) (F : C(I → G, ℝ)) : ∫ z, φ z * F z ∂pr ν I = ∫ z, φ z * av ν s F z ∂pr ν I := by
  have h1 := integral_av ν s (φ * F)
  have e : ∀ z, av ν s (φ * F) z = φ z * av ν s F z := fun z => by
    show ∫ g, φ (update z s g) * F (update z s g) ∂ν = φ z * ∫ g, F (update z s g) ∂ν
    simp only [h z]
    rw [integral_const_mul]
  simp only [e] at h1
  exact h1.symm

/-- **A function that does not read the links of the list sees only the average.** -/
theorem pull (l : List I) {φ : C(I → G, ℝ)} (h : ∀ s ∈ l, Free s φ) (F : C(I → G, ℝ)) :
    ∫ z, φ z * F z ∂pr ν I = ∫ z, φ z * avL ν l F z ∂pr ν I := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [ih fun t ht => h t (List.mem_cons_of_mem _ ht), pull_av ν (h s List.mem_cons_self)]
    rfl

/-- Two links at `p`. -/
def at2 (a b : I) (z : I → G) (p : G × G) : I → G := update (update z a p.1) b p.2

theorem continuous_at2 (a b : I) (z : I → G) : Continuous (at2 a b z) := by
  have h1 : Continuous fun p : G × G => update z a p.1 := (cont_update a z).comp continuous_fst
  exact Continuous.update (A := fun _ : I => G) h1 b continuous_snd

theorem av_av (a b : I) (F : C(I → G, ℝ)) (z : I → G) : av ν a (av ν b F) z = ∫ p, F (at2 a b z p) ∂(ν.prod ν) := by
  have h : Integrable (fun p : G × G => F (at2 a b z p)) (ν.prod ν) := integrable_cont _ (F.continuous.comp (continuous_at2 a b z))
  rw [integral_prod _ h]
  rfl

theorem integral_at2 (a b : I) (F : C(I → G, ℝ)) : ∫ z, F z ∂pr ν I = ∫ z, ∫ p, F (at2 a b z p) ∂(ν.prod ν) ∂pr ν I := by
  rw [← integral_av ν b F, ← integral_av ν a (av ν b F)]
  simp only [av_av]

/-! ## The subspaces of a patch -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (e : ι → I)

/-- The functions that read, of the patch, only the links of `A`. -/
def rdS (A : Finset ι) : Submodule ℝ C(I → G, ℝ) where
  carrier := {f | ∀ k, k ∉ A → Free (e k) f}
  add_mem' {a b} ha hb k hk := (FreeS (e k)).add_mem (ha k hk) (hb k hk)
  zero_mem' k _ := (FreeS (G := G) (e k)).zero_mem
  smul_mem' c _ hf k hk := (FreeS (e k)).smul_mem c (hf k hk)

theorem rdS_mono {A B : Finset ι} (h : A ⊆ B) : rdS (G := G) e A ≤ rdS e B := fun _ hf k hk => hf k fun h' => hk (h h')

/-- Their closures in `L²`. -/
def rd : Reads ι (L2 (pr ν I)) where
  V A := ((rdS e A).map (emb ν ρ)).topologicalClosure
  closed _ := Submodule.isClosed_topologicalClosure _
  mono h := Submodule.topologicalClosure_mono (Submodule.map_mono (rdS_mono e h))

theorem emb_mem_rd {A : Finset ι} {f : C(I → G, ℝ)} (hf : f ∈ rdS e A) : emb ν ρ f ∈ (rd ν ρ e).V A :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem hf)

theorem rd_erase (i : ι) : (rd ν ρ e).V (univ.erase i) = Kf ν ρ (e i) := by
  have h : rdS (G := G) e (univ.erase i) = FreeS (e i) := by
    ext f
    refine ⟨fun hf => hf i (by simp), fun hf k hk => ?_⟩
    have : k = i := by simpa using hk
    rw [this]; exact hf
  show ((rdS e (univ.erase i)).map (emb ν ρ)).topologicalClosure = _
  rw [h]; rfl

/-- The projection off one link is the fluctuation of that link. -/
theorem loss_eq (i : ι) (x : L2 (pr ν I)) : lossMap (Kf ν ρ) (e i) x = x - (rd ν ρ e).Q (univ.erase i) x := by
  have h1 : (rd ν ρ e).Q (univ.erase i) x ∈ Kf ν ρ (e i) := by rw [← rd_erase]; exact (rd ν ρ e).Q_mem _ x
  have h2 : x - (rd ν ρ e).Q (univ.erase i) x ∈ (Kf ν ρ (e i))ᗮ := by
    rw [← rd_erase]; exact ((rd ν ρ e).V (univ.erase i)).sub_starProjection_mem_orthogonal x
  have h3 : lossMap (Kf ν ρ) (e i) (x - (rd ν ρ e).Q (univ.erase i) x) = x - (rd ν ρ e).Q (univ.erase i) x :=
    ((Kf ν ρ (e i))ᗮ.starProjection_eq_self_iff).2 h2
  rw [map_sub, loss_zero _ _ h1, sub_zero] at h3
  exact h3

/-! ## Two links in `L²` -/

section pair

variable {e} (he : Injective e) {A : Finset ι} {i j : ι} (hij : i ≠ j) (hi : i ∉ A) (hj : j ∉ A) {l : List I}
  (hl : ∀ k, k ∉ A → k ≠ i → k ≠ j → e k ∈ l) (hl' : ∀ s ∈ l, ∃ k, k ∉ A ∧ k ≠ i ∧ k ≠ j ∧ s = e k)

include he hij hi hj hl hl'

/-- The mean given the links of `A`. -/
theorem exists_mean {f : C(I → G, ℝ)} (hf : f ∈ rdS e (insert i A)) : ∃ c : C(I → G, ℝ), c ∈ rdS e A ∧
    (∀ z, ∫ p, (f - c) (at2 (e i) (e j) z p) * avL ν l ρ.w (at2 (e i) (e j) z p) ∂(ν.prod ν) = 0) ∧ (rd ν ρ e).Q A (emb ν ρ f) = emb ν ρ c := by
  set w := avL ν l ρ.w with hw
  have pw : ∀ z, 0 < w z := avL_pos ν l ρ.pos
  set D := av ν (e i) (av ν (e j) w) with hD
  have pD : ∀ z, 0 < D z := avL_pos ν [e i, e j] pw
  set N := av ν (e i) (av ν (e j) (f * w)) with hN
  set c : C(I → G, ℝ) := ⟨fun z => N z / D z, N.continuous.div D.continuous fun z => (pD z).ne'⟩ with hc
  have hfree : ∀ F : C(I → G, ℝ), (∀ s ∈ l, Free s F) → av ν (e i) (av ν (e j) F) ∈ rdS e A := fun F hF k hk => by
    by_cases h1 : k = i
    · rw [h1]; exact av_free ν _ _
    · refine av_keeps ν ?_
      by_cases h2 : k = j
      · rw [h2]; exact av_free ν _ _
      · exact av_keeps ν (hF _ (hl k hk h1 h2))
  have wl : ∀ s ∈ l, Free s w := fun s hs => avL_free ν l ρ.w hs
  have fl : ∀ s ∈ l, Free s f := fun s hs => by
    obtain ⟨k, h1, h2, h3, rfl⟩ := hl' s hs
    exact hf k (by simp [h1, h2])
  have cA : c ∈ rdS e A := fun k hk z g => by
    show N (update z (e k) g) / D (update z (e k) g) = N z / D z
    rw [hfree (f * w) (fun s hs z g => by show f _ * w _ = f _ * w _; rw [fl s hs, wl s hs]) k hk z g, hfree w wl k hk z g]
  have cc : ∀ z p, c (at2 (e i) (e j) z p) = c z := fun z p => by unfold at2; rw [cA j hj, cA i hi]
  have h0 : ∀ z, ∫ p, (f - c) (at2 (e i) (e j) z p) * w (at2 (e i) (e j) z p) ∂(ν.prod ν) = 0 := fun z => by
    have hc2 := continuous_at2 (G := G) (e i) (e j) z
    have e1 : ∀ p, (f - c) (at2 (e i) (e j) z p) * w (at2 (e i) (e j) z p) = (f * w) (at2 (e i) (e j) z p) - c z * w (at2 (e i) (e j) z p) := fun p => by
      show (f _ - c _) * w _ = f _ * w _ - _
      rw [cc]; ring
    simp only [e1]
    have i1 : Integrable (fun p : G × G => (f * w) (at2 (e i) (e j) z p)) (ν.prod ν) := integrable_cont _ ((f * w).continuous.comp hc2)
    have i2 : Integrable (fun p : G × G => c z * w (at2 (e i) (e j) z p)) (ν.prod ν) :=
      integrable_cont _ (continuous_const.mul (w.continuous.comp hc2))
    rw [integral_sub i1 i2, integral_const_mul, ← av_av, ← av_av]
    show N z - N z / D z * D z = 0
    rw [div_mul_cancel₀ _ (pD z).ne', sub_self]
  refine ⟨c, cA, h0, ?_⟩
  have horth : (rd ν ρ e).Q A (emb ν ρ (f - c)) = 0 := by
    refine (((rd ν ρ e).V A).starProjection_apply_eq_zero_iff).2 ?_
    show emb ν ρ (f - c) ∈ (((rdS e A).map (emb ν ρ)).topologicalClosure)ᗮ
    rw [Submodule.orthogonal_closure]
    rintro _ ⟨φ, hφ, rfl⟩
    rw [inner_emb]
    have hφ' : φ ∈ rdS e A := hφ
    have φl : ∀ s ∈ l, Free s (φ * (f - c)) := fun s hs z g => by
      obtain ⟨k, h1, h2, h3, rfl⟩ := hl' s hs
      show φ _ * (f _ - c _) = φ _ * (f _ - c _)
      rw [hφ' k h1, fl _ hs, cA k h1]
    have h1 := pull ν l φl ρ.w
    have e1 : ∫ z, φ z * (f - c) z * ρ.w z ∂pr ν I = ∫ z, (φ * (f - c)) z * ρ.w z ∂pr ν I := rfl
    rw [e1, h1, ← hw]
    have h2 := integral_at2 ν (e i) (e j) (φ * (f - c) * w)
    have e2 : ∫ z, (φ * (f - c)) z * w z ∂pr ν I = ∫ z, (φ * (f - c) * w) z ∂pr ν I := rfl
    rw [e2, h2]
    have e3 : ∀ z, ∫ p, (φ * (f - c) * w) (at2 (e i) (e j) z p) ∂(ν.prod ν) = 0 := fun z => by
      have e4 : ∀ p, (φ * (f - c) * w) (at2 (e i) (e j) z p) = φ z * ((f - c) (at2 (e i) (e j) z p) * w (at2 (e i) (e j) z p)) := fun p => by
        show φ (at2 (e i) (e j) z p) * _ * _ = _
        have : φ (at2 (e i) (e j) z p) = φ z := by unfold at2; rw [hφ' j hj, hφ' i hi]
        rw [this]; ring
      simp only [e4]
      rw [integral_const_mul, h0 z, mul_zero]
    simp only [e3, integral_zero]
  have e5 : emb ν ρ f = emb ν ρ (f - c) + emb ν ρ c := by rw [← map_add, sub_add_cancel]
  rw [e5, map_add, horth, zero_add, (rd ν ρ e).Q_of_mem (emb_mem_rd ν ρ e cA)]

/-- The bound for continuous functions. -/
theorem pair_cont {κ : ℝ} (hκ : 0 ≤ κ) (H : ∀ z, Cor2 ν (fun p => avL ν l ρ.w (at2 (e i) (e j) z p)) κ) {f g : C(I → G, ℝ)}
    (hf : f ∈ rdS e (insert i A)) (hg : g ∈ rdS e (insert j A))
    (h0 : ∀ z, ∫ p, f (at2 (e i) (e j) z p) * avL ν l ρ.w (at2 (e i) (e j) z p) ∂(ν.prod ν) = 0) :
    |⟪emb ν ρ f, emb ν ρ g⟫_ℝ| ≤ κ * (‖emb ν ρ f‖ * ‖emb ν ρ g‖) := by
  set w := avL ν l ρ.w with hw
  have pw : ∀ z, 0 < w z := avL_pos ν l ρ.pos
  have hne : e i ≠ e j := fun h => hij (he h)
  have fl : ∀ s ∈ l, Free s f := fun s hs => by
    obtain ⟨k, h1, h2, h3, rfl⟩ := hl' s hs
    exact hf k (by simp [h1, h2])
  have gl : ∀ s ∈ l, Free s g := fun s hs => by
    obtain ⟨k, h1, h2, h3, rfl⟩ := hl' s hs
    exact hg k (by simp [h1, h3])
  have ef : ∀ z p, f (at2 (e i) (e j) z p) = f (update z (e i) p.1) := fun z p => by
    unfold at2; exact hf j (by simp [hj, hij.symm]) _ _
  have eg : ∀ z p, g (at2 (e i) (e j) z p) = g (update z (e j) p.2) := fun z p => by
    unfold at2; rw [update_comm hne]; exact hg i (by simp [hi, hij]) _ _
  -- the three integrals over the averaged weight
  have red : ∀ a b : C(I → G, ℝ), (∀ s ∈ l, Free s a) → (∀ s ∈ l, Free s b) →
      ∫ z, a z * b z * ρ.w z ∂pr ν I = ∫ z, av ν (e i) (av ν (e j) (a * b * w)) z ∂pr ν I := fun a b ha hb => by
    have h1 := pull ν l (φ := a * b) (fun s hs z g => by show a _ * b _ = a _ * b _; rw [ha s hs, hb s hs]) ρ.w
    rw [integral_av, integral_av]; exact h1
  set X := av ν (e i) (av ν (e j) (f * f * w)) with hX
  set Y := av ν (e i) (av ν (e j) (g * g * w)) with hY
  have X0 : ∀ z, 0 ≤ X z := fun z => by
    rw [hX, av_av]; exact integral_nonneg fun p => mul_nonneg (mul_self_nonneg _) (pw _).le
  have Y0 : ∀ z, 0 ≤ Y z := fun z => by
    rw [hY, av_av]; exact integral_nonneg fun p => mul_nonneg (mul_self_nonneg _) (pw _).le
  have nf : ‖emb ν ρ f‖ ^ 2 = ∫ z, X z ∂pr ν I := by rw [← real_inner_self_eq_norm_sq, inner_emb, red f f fl fl]
  have ng : ‖emb ν ρ g‖ ^ 2 = ∫ z, Y z ∂pr ν I := by rw [← real_inner_self_eq_norm_sq, inner_emb, red g g gl gl]
  have pt : ∀ z, |av ν (e i) (av ν (e j) (f * g * w)) z| ≤ κ * (Real.sqrt (X z) * Real.sqrt (Y z)) := fun z => by
    have h1 := H z ⟨fun x => f (update z (e i) x), f.continuous.comp (cont_update _ z)⟩ ⟨fun x => g (update z (e j) x), g.continuous.comp (cont_update _ z)⟩
      (by
        have := h0 z
        simp only [ef] at this
        exact this)
    simp only [ContinuousMap.coe_mk] at h1
    rw [av_av, ← Real.sqrt_mul (X0 z), hX, hY, av_av, av_av]
    have e1 : ∀ p, (f * g * w) (at2 (e i) (e j) z p) = f (update z (e i) p.1) * g (update z (e j) p.2) * w (at2 (e i) (e j) z p) := fun p => by
      show f _ * g _ * w _ = _; rw [ef, eg]
    have e2 : ∀ p, (f * f * w) (at2 (e i) (e j) z p) = f (update z (e i) p.1) ^ 2 * w (at2 (e i) (e j) z p) := fun p => by
      show f _ * f _ * w _ = _; rw [ef]; ring
    have e3 : ∀ p, (g * g * w) (at2 (e i) (e j) z p) = g (update z (e j) p.2) ^ 2 * w (at2 (e i) (e j) z p) := fun p => by
      show g _ * g _ * w _ = _; rw [eg]; ring
    simp only [e1, e2, e3]
    exact h1
  have cX : Continuous fun z => Real.sqrt (X z) := Real.continuous_sqrt.comp X.continuous
  have cY : Continuous fun z => Real.sqrt (Y z) := Real.continuous_sqrt.comp Y.continuous
  have hcs := cs (pr ν I) cX cY
  simp only [Real.mul_self_sqrt (X0 _), Real.mul_self_sqrt (Y0 _)] at hcs
  rw [← nf, ← ng, ← mul_pow] at hcs
  have hI : ∫ z, Real.sqrt (X z) * Real.sqrt (Y z) ∂pr ν I ≤ ‖emb ν ρ f‖ * ‖emb ν ρ g‖ := le_of_sq_le_sq hcs (by positivity)
  rw [inner_emb, red f g fl gl]
  calc _ ≤ ∫ z, |av ν (e i) (av ν (e j) (f * g * w)) z| ∂pr ν I := abs_integral_le_integral_abs
    _ ≤ ∫ z, κ * (Real.sqrt (X z) * Real.sqrt (Y z)) ∂pr ν I :=
        integral_mono (int_c ν (by fun_prop)) (int_c ν (continuous_const.mul (cX.mul cY))) pt
    _ = κ * ∫ z, Real.sqrt (X z) * Real.sqrt (Y z) ∂pr ν I := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hI hκ

/-- **Two links of a patch in `L²`.** -/
theorem pair_of_cor2 {κ : ℝ} (hκ : 0 ≤ κ) (H : ∀ z, Cor2 ν (fun p => avL ν l ρ.w (at2 (e i) (e j) z p)) κ) {u v : L2 (pr ν I)}
    (hu : u ∈ (rd ν ρ e).V (insert i A)) (hv : v ∈ (rd ν ρ e).V (insert j A)) (h0 : (rd ν ρ e).Q A u = 0) :
    |⟪u, v⟫_ℝ| ≤ κ * (‖u‖ * ‖v‖) := by
  set Q := (rd ν ρ e).Q A with hQ
  have key : |⟪u - Q u, v⟫_ℝ| ≤ κ * (‖u - Q u‖ * ‖v‖) := by
    have h1 : ∀ g ∈ rdS e (insert j A), ∀ x ∈ (rd ν ρ e).V (insert i A), |⟪x - Q x, emb ν ρ g⟫_ℝ| ≤ κ * (‖x - Q x‖ * ‖emb ν ρ g‖) := fun g hg x hx => by
      have hcl : IsClosed {x : L2 (pr ν I) | |⟪x - Q x, emb ν ρ g⟫_ℝ| ≤ κ * (‖x - Q x‖ * ‖emb ν ρ g‖)} := isClosed_le (by fun_prop) (by fun_prop)
      refine closure_minimal ?_ hcl hx
      rintro _ ⟨f, hf, rfl⟩
      obtain ⟨c, cA, c0, hc⟩ := exists_mean ν ρ he hij hi hj hl hl' hf
      show |⟪emb ν ρ f - Q (emb ν ρ f), emb ν ρ g⟫_ℝ| ≤ κ * (‖emb ν ρ f - Q (emb ν ρ f)‖ * ‖emb ν ρ g‖)
      rw [hc, ← map_sub]
      exact pair_cont ν ρ he hij hi hj hl hl' hκ H (Submodule.sub_mem _ hf (rdS_mono e (subset_insert i A) cA)) hg c0
    have hcl : IsClosed {y : L2 (pr ν I) | |⟪u - Q u, y⟫_ℝ| ≤ κ * (‖u - Q u‖ * ‖y‖)} := isClosed_le (by fun_prop) (by fun_prop)
    refine closure_minimal ?_ hcl hv
    rintro _ ⟨g, hg, rfl⟩
    exact h1 g hg u hu
  rw [h0, sub_zero] at key
  exact key

end pair

/-! ## The loss of the patch -/

/-- **The patch inequality from the spread about the mean given the outside.** -/
theorem patchLoss_of_poincare {e : ι → I} (he : Injective e) {δ : ℝ} (hδ : δ ≤ 1)
    (h : ∀ x : L2 (pr ν I), (1 - δ) * ‖x - (rd ν ρ e).Q ∅ x‖ ^ 2 ≤ ∑ i, ‖x - (rd ν ρ e).Q (univ.erase i) x‖ ^ 2) :
    PatchLoss ν ρ (univ.image e) δ := by
  intro f
  set x := emb ν ρ f with hx
  have e1 : ∑ i ∈ univ.image e, ∫ z, (f - fl ν ρ i f) z ^ 2 * ρ.w z ∂pr ν I = ∑ k, ‖x - (rd ν ρ e).Q (univ.erase k) x‖ ^ 2 := by
    rw [sum_image fun a _ b _ h => he h]
    refine sum_congr rfl fun k _ => ?_
    rw [← loss_eq, hx, loss_emb, norm_emb_sq]
  have e2 : ∫ z, (∑ i ∈ univ.image e, (f - fl ν ρ i f)) z ^ 2 * ρ.w z ∂pr ν I = ‖∑ k, (x - (rd ν ρ e).Q (univ.erase k) x)‖ ^ 2 := by
    rw [← norm_emb_sq, map_sum, sum_image fun a _ b _ h => he h]
    refine congrArg (fun y => ‖y‖ ^ 2) (sum_congr rfl fun k _ => ?_)
    rw [← loss_eq, hx, loss_emb]
  rw [e1, e2]
  set R := rd ν ρ e
  set N := ∑ k, ‖x - R.Q (univ.erase k) x‖ ^ 2 with hN
  set B := ∑ k, (x - R.Q (univ.erase k) x) with hB
  have hN0 : 0 ≤ N := sum_nonneg fun _ _ => sq_nonneg _
  have hk : ∀ k, ⟪x - R.Q (univ.erase k) x, x - R.Q ∅ x⟫_ℝ = ‖x - R.Q (univ.erase k) x‖ ^ 2 := fun k => by
    have a1 : ⟪x - R.Q (univ.erase k) x, R.Q ∅ x⟫_ℝ = 0 := by
      have hm : R.Q ∅ x ∈ R.V (univ.erase k) := R.mono (empty_subset _) (R.Q_mem ∅ x)
      rw [inner_sub_left, R.inner_Q_mem x hm, sub_self]
    rw [inner_sub_right, a1, sub_zero, R.norm_sub_Q, inner_sub_left, R.inner_Q, real_inner_self_eq_norm_sq]
  have hBN : ⟪B, x - R.Q ∅ x⟫_ℝ = N := by rw [hB, sum_inner]; exact sum_congr rfl fun k _ => hk k
  have h1 := h x
  have h2 : N ^ 2 ≤ ‖B‖ ^ 2 * ‖x - R.Q ∅ x‖ ^ 2 := by
    rw [← hBN, ← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; positivity
  · have h3 : (1 - δ) * N * N ≤ ‖B‖ ^ 2 * N := by
      calc _ = (1 - δ) * N ^ 2 := by ring
        _ ≤ (1 - δ) * (‖B‖ ^ 2 * ‖x - R.Q ∅ x‖ ^ 2) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = ‖B‖ ^ 2 * ((1 - δ) * ‖x - R.Q ∅ x‖ ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    exact le_of_mul_le_mul_right h3 h0

end RH.PatchGap

#print axioms RH.PatchGap.pair_of_cor2
#print axioms RH.PatchGap.patchLoss_of_poincare
