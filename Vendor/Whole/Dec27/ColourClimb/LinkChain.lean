import Vendor.Whole.Dec27.PrimeOrbits.LinkCount
import Vendor.Whole.Dec27.DefectClimb.SlicePath

/-!
# A chain of slices with a different kernel in each step, bounded link by link

Tom, 2026-12-27: "Go for one β₀ for all N on every thickness; weak coupling stays open".

* `Con μ K c`: the kernel `K` contracts `∫ f²` by `c²`.
* `con_turn`: the kernel `w(a v b x⁻¹) - 1` of one link contracts by `u`, when the step of the weight `w` contracts functions of mean zero by `u` (`RH.PrimeOrbits.One`): the constant is taken away, so all functions pay. `con_unit`: the kernel `1` contracts by `1`.
* **`con_tens`**: a product of kernels, one for each link, contracts by the product of the factors.
* **`cycle_le`**: a closed chain of kernels, one for each time step, is at most the product of their factors, when the two steps next to the time `0` are bounded by theirs in sup norm. Nothing is assumed on signs or symmetry.

On which theorems of the tree: `RH.TransferOperator.integral_path`, `cyclic_eq_iter` (one kernel, here one for each step) and `RH.PrimeOrbits.steps_list` (one weight, here one kernel for each link).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.ColourClimb

open MeasureTheory Function Filter RH.TransferOperator RH.PrimeOrbits RH.PatchGap RH.SpectralWeight

/-! ### A chain -/

section chain

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The kernel contracts `∫ f²` by `c²`. -/
def Con (K : C(X × X, ℝ)) (c : ℝ) : Prop := ∀ φ : C(X, ℝ), ∫ x, act μ K φ x ^ 2 ∂μ ≤ c ^ 2 * ∫ x, φ x ^ 2 ∂μ

variable {μ}

theorem con_left {K : C(X × X, ℝ)} {c d : ℝ} (h : Con μ K c) (σ : C(X, ℝ)) (hσ : ∀ x, |σ x| ≤ d) : Con μ ⟨fun p => σ p.1 * K p, (σ.continuous.comp continuous_fst).mul K.continuous⟩ (d * c) := fun φ => by
  have e : ∀ x, act μ ⟨fun p => σ p.1 * K p, (σ.continuous.comp continuous_fst).mul K.continuous⟩ φ x = σ x * act μ K φ x := fun x => by
    rw [act_apply, act_apply, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y => mul_assoc _ _ _)
  simp only [e]
  calc ∫ x, (σ x * act μ K φ x) ^ 2 ∂μ ≤ ∫ x, d ^ 2 * act μ K φ x ^ 2 ∂μ := by
        refine integral_mono (integrable_cont μ ((σ.continuous.mul (act μ K φ).continuous).pow 2)) (integrable_cont μ (continuous_const.mul ((act μ K φ).continuous.pow 2))) fun x => ?_
        simp only [mul_pow]
        exact mul_le_mul_of_nonneg_right (sq_le_sq.2 ((hσ x).trans (le_abs_self d))) (sq_nonneg _)
    _ = d ^ 2 * ∫ x, act μ K φ x ^ 2 ∂μ := integral_const_mul _ _
    _ ≤ d ^ 2 * (c ^ 2 * ∫ x, φ x ^ 2 ∂μ) := mul_le_mul_of_nonneg_left (h φ) (sq_nonneg d)
    _ = _ := by ring

/-- The weight of an open path with a kernel for each step. -/
def pathK : (n : ℕ) → (Fin (n + 1) → C(X × X, ℝ)) → X → X → (Fin n → X) → ℝ
  | 0, K, x, y, _ => K 0 (x, y)
  | n + 1, K, x, y, z => K 0 (x, z 0) * pathK n (Fin.tail K) (z 0) y (Fin.tail z)

theorem continuous_pathK (n : ℕ) (K : Fin (n + 1) → C(X × X, ℝ)) : Continuous fun p : X × X × (Fin n → X) => pathK n K p.1 p.2.1 p.2.2 := by
  induction n with
  | zero => exact (K 0).continuous.comp (by fun_prop)
  | succ n ih =>
    have h1 : Continuous fun p : X × X × (Fin (n + 1) → X) => K 0 (p.1, p.2.2 0) := (K 0).continuous.comp (by fun_prop)
    have h2 : Continuous fun p : X × X × (Fin (n + 1) → X) => (p.2.2 0, p.2.1, Fin.tail p.2.2) := by
      refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) ?_)
      exact continuous_pi fun i => (continuous_apply i.succ).comp (continuous_snd.comp continuous_snd)
    exact h1.mul ((ih (Fin.tail K)).comp h2)

variable (μ) in
/-- The composed kernel. -/
def iterK : (n : ℕ) → (Fin (n + 1) → C(X × X, ℝ)) → C(X × X, ℝ)
  | 0, K => K 0
  | n + 1, K => comp μ (K 0) (iterK n (Fin.tail K))

theorem integral_pathK (n : ℕ) (K : Fin (n + 1) → C(X × X, ℝ)) (x y : X) : ∫ z, pathK n K x y z ∂(Measure.pi fun _ : Fin n => μ) = iterK μ n K (x, y) := by
  induction n generalizing x with
  | zero =>
    simp only [pathK, iterK]
    rw [Measure.pi_of_empty (fun _ : Fin 0 => μ) default, integral_dirac]
  | succ n ih =>
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
    rw [← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm)]
    have hv : ∀ p : X × (Fin n → X), pathK (n + 1) K x y ((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p) = K 0 (x, p.1) * pathK n (Fin.tail K) p.1 y p.2 := fun p => by
      have e : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm p : Fin (n + 1) → X) = Fin.cons p.1 p.2 := Fin.insertNth_zero' p.1 p.2
      rw [e, pathK, Fin.cons_zero, Fin.tail_cons]
    simp only [hv]
    have hc : Continuous fun p : X × (Fin n → X) => K 0 (x, p.1) * pathK n (Fin.tail K) p.1 y p.2 :=
      ((K 0).continuous.comp (by fun_prop)).mul ((continuous_pathK n (Fin.tail K)).comp (f := fun p : X × (Fin n → X) => (p.1, y, p.2)) (by fun_prop))
    rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), iterK, RH.TransferOperator.comp_apply]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [integral_const_mul, ih (Fin.tail K) z]

theorem pathK_eq_prod (n : ℕ) (K : Fin (n + 1) → C(X × X, ℝ)) (x y : X) (z : Fin n → X) :
    pathK n K x y z = ∏ t : Fin (n + 1), K t ((Fin.cons x z : Fin (n + 1) → X) t, (Fin.snoc z y : Fin (n + 1) → X) t) := by
  induction n generalizing x with
  | zero => simp [pathK, Fin.snoc]
  | succ n ih =>
    have hs : (Fin.snoc z y : Fin (n + 2) → X) = Fin.cons (z 0) (Fin.snoc (Fin.tail z) y : Fin (n + 1) → X) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    rw [pathK, ih, hs, Fin.prod_univ_succ (n := n + 1), Fin.cons_self_tail]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]

theorem prod_cycle (n : ℕ) (K : Fin (n + 1) → C(X × X, ℝ)) (u : Fin (n + 1) → X) : ∏ t : Fin (n + 1), K t (u t, u (t + 1)) = pathK n K (u 0) (u 0) (Fin.tail u) := by
  rw [pathK_eq_prod, Fin.cons_self_tail]
  refine Finset.prod_congr rfl fun t _ => ?_
  congr 2
  refine Fin.lastCases ?_ (fun i => ?_) t
  · rw [Fin.last_add_one, Fin.snoc_last]
  · rw [Fin.coeSucc_eq_succ, Fin.snoc_castSucc]; rfl

/-- **A closed chain is the diagonal of the composed kernel.** -/
theorem cycle_eq (n : ℕ) (K : Fin (n + 1) → C(X × X, ℝ)) : ∫ u : Fin (n + 1) → X, ∏ t : Fin (n + 1), K t (u t, u (t + 1)) ∂(Measure.pi fun _ : Fin (n + 1) => μ) = ∫ x, iterK μ n K (x, x) ∂μ := by
  simp only [prod_cycle]
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  rw [← hmp.integral_comp' (f := (MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm)]
  have hv : ∀ p : X × (Fin n → X), pathK n K (((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X) 0) (((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X) 0)
      (Fin.tail ((MeasurableEquiv.piFinSuccAbove (fun _ => X) 0).symm p : Fin (n + 1) → X)) = pathK n K p.1 p.1 p.2 := fun p => by
    have e : ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm p : Fin (n + 1) → X) = Fin.cons p.1 p.2 := Fin.insertNth_zero' p.1 p.2
    rw [e, Fin.cons_zero, Fin.tail_cons]
  simp only [hv]
  have hc : Continuous fun p : X × (Fin n → X) => pathK n K p.1 p.1 p.2 := (continuous_pathK n K).comp (f := fun p : X × (Fin n → X) => (p.1, p.1, p.2)) (by fun_prop)
  rw [integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact integral_congr_ae (Eventually.of_forall fun x => integral_pathK n K x x)

/-- Each step pays its factor, the last one in sup norm. -/
theorem iterK_sq (n : ℕ) (K : Fin (n + 1) → C(X × X, ℝ)) (c : Fin (n + 1) → ℝ) (h : ∀ t, t ≠ Fin.last n → Con μ (K t) (c t)) (hl : ∀ p, |K (Fin.last n) p| ≤ c (Fin.last n)) (y : X) :
    ∫ x, iterK μ n K (x, y) ^ 2 ∂μ ≤ (∏ t, c t) ^ 2 := by
  induction n with
  | zero =>
    have hc : Continuous fun x => iterK μ 0 K (x, y) ^ 2 := ((iterK μ 0 K).continuous.comp (Continuous.prodMk_left y)).pow 2
    calc ∫ x, iterK μ 0 K (x, y) ^ 2 ∂μ ≤ ∫ _, c 0 ^ 2 ∂μ := integral_mono (integrable_cont μ hc) (integrable_const _) fun x => sq_le_sq.2 ((hl (x, y)).trans (le_abs_self _))
      _ = _ := by simp
  | succ n ih =>
    let φ : C(X, ℝ) := ⟨fun x => iterK μ n (Fin.tail K) (x, y), (iterK μ n (Fin.tail K)).continuous.comp (Continuous.prodMk_left y)⟩
    have e : ∀ x, iterK μ (n + 1) K (x, y) = act μ (K 0) φ x := fun x => by rw [act_apply]; rfl
    simp only [e]
    refine (h 0 (by simp [Fin.ext_iff]) φ).trans ?_
    rw [Fin.prod_univ_succ, mul_pow]
    exact mul_le_mul_of_nonneg_left (ih (Fin.tail K) (Fin.tail c) (fun t ht => h t.succ fun e => ht (Fin.succ_injective _ (e.trans (Fin.succ_last n).symm))) hl) (sq_nonneg _)

/-- **A closed chain of `m + 2` kernels is at most the product of their factors**: contraction factors, except for the first and the last step, where the factor bounds the kernel. -/
theorem cycle_le {m : ℕ} (K : ZMod (m + 2) → C(X × X, ℝ)) {e : ZMod (m + 2) → ℝ} (he : ∀ t, 0 ≤ e t) (hs : ∀ t, t = 0 ∨ t + 1 = 0 → ∀ p, |K t p| ≤ e t) (hc : ∀ t, t ≠ 0 → t + 1 ≠ 0 → Con μ (K t) (e t)) :
    |∫ u, ∏ t : ZMod (m + 2), K t (u t, u (t + 1)) ∂(Measure.pi fun _ : ZMod (m + 2) => μ)| ≤ ∏ t, e t := by
  have h1 : ∫ u, ∏ t : ZMod (m + 2), K t (u t, u (t + 1)) ∂(Measure.pi fun _ : ZMod (m + 2) => μ) = ∫ x, iterK μ (m + 1) K (x, x) ∂μ := cycle_eq (m + 1) K
  have h2 : ∏ t, e t = e 0 * ∏ t : Fin (m + 1), e (Fin.succ t) := Fin.prod_univ_succ (n := m + 1) e
  have hP : 0 ≤ ∏ t : Fin (m + 1), e (Fin.succ t) := Finset.prod_nonneg fun t _ => he _
  have key : ∀ x, |iterK μ (m + 1) K (x, x)| ≤ e 0 * ∏ t : Fin (m + 1), e (Fin.succ t) := fun x => by
    have hφ : Continuous fun z => iterK μ m (Fin.tail K) (z, x) := (iterK μ m (Fin.tail K)).continuous.comp (Continuous.prodMk_left x)
    have hK : Continuous fun z => K 0 (x, z) := (K 0).continuous.comp (Continuous.prodMk_right x)
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg (he 0) hP)
    calc iterK μ (m + 1) K (x, x) ^ 2 = (∫ z, K 0 (x, z) * iterK μ m (Fin.tail K) (z, x) ∂μ) ^ 2 := rfl
      _ ≤ ∫ z, (K 0 (x, z) * iterK μ m (Fin.tail K) (z, x)) ^ 2 ∂μ := RH.SlicePath.sq_integral_le (hK.mul hφ)
      _ ≤ ∫ z, e 0 ^ 2 * iterK μ m (Fin.tail K) (z, x) ^ 2 ∂μ := by
          refine integral_mono (integrable_cont μ ((hK.mul hφ).pow 2)) (integrable_cont μ (continuous_const.mul (hφ.pow 2))) fun z => ?_
          simp only [mul_pow]
          exact mul_le_mul_of_nonneg_right (sq_le_sq.2 ((hs 0 (Or.inl rfl) (x, z)).trans (le_abs_self _))) (sq_nonneg _)
      _ = e 0 ^ 2 * ∫ z, iterK μ m (Fin.tail K) (z, x) ^ 2 ∂μ := integral_const_mul _ _
      _ ≤ e 0 ^ 2 * (∏ t : Fin (m + 1), e (Fin.succ t)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (iterK_sq m (Fin.tail K) (fun t => e (Fin.succ t)) (fun t ht => ?_) (fun p => ?_) x) (sq_nonneg _)
          · refine hc (Fin.succ t) (Fin.succ_ne_zero t) fun h => ht ?_
            have h3 : Fin.succ t = Fin.last (m + 1) := by
              by_contra hne
              obtain ⟨j, hj⟩ := Fin.exists_castSucc_eq.2 hne
              have h4 : (Fin.castSucc j + 1 : Fin (m + 2)) = 0 := by rw [hj]; exact h
              rw [Fin.coeSucc_eq_succ] at h4
              exact Fin.succ_ne_zero j h4
            exact Fin.succ_injective _ (h3.trans (Fin.succ_last m).symm)
          · refine hs (Fin.succ (Fin.last m)) (Or.inr ?_) p
            show (Fin.succ (Fin.last m) + 1 : Fin (m + 2)) = 0
            rw [Fin.succ_last, Fin.last_add_one]
      _ = _ := by rw [mul_pow]
  rw [h1, h2]
  have hd : Continuous fun x => iterK μ (m + 1) K (x, x) := (iterK μ (m + 1) K).continuous.comp (continuous_id.prodMk continuous_id)
  calc |∫ x, iterK μ (m + 1) K (x, x) ∂μ| ≤ ∫ x, |iterK μ (m + 1) K (x, x)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _, e 0 * ∏ t : Fin (m + 1), e (Fin.succ t) ∂μ := integral_mono (integrable_cont μ hd.abs) (integrable_const _) key
    _ = _ := by simp

end chain

/-! ### A product of kernels, one for each link -/

section links

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {I : Type} [Fintype I] [DecidableEq I]

/-- The kernel `k` on the link `i`. -/
def onLink (k : C(G × G, ℝ)) (i : I) (f : C(I → G, ℝ)) : C(I → G, ℝ) :=
  ⟨fun z => ∫ g, k (z i, g) * f (update z i g) ∂ν, by
    have h : Continuous (Function.uncurry fun (z : I → G) (g : G) => k (z i, g) * f (update z i g)) :=
      (k.continuous.comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)).mul (f.continuous.comp (Continuous.update (A := fun _ : I => G) continuous_fst i continuous_snd))
    have h2 := continuous_parametric_integral_of_continuous (μ := ν) h isCompact_univ
    simpa using h2⟩

variable {ν}

theorem nrm_onLink {k : C(G × G, ℝ)} {c : ℝ} (h : Con ν k c) (i : I) (f : C(I → G, ℝ)) : nrm ν (onLink ν k i f) ≤ c ^ 2 * nrm ν f := by
  unfold nrm
  have hup := fun (F : C(I → G, ℝ)) => YMIRBasin.ConcreteLink.integral_pi_update (fun _ : I => ν) (fun z => F z ^ 2) (int_c ν (F.continuous.pow 2)) i
  have cF : ∀ F : C(I → G, ℝ), Continuous fun z => ∫ v, F (update z i v) ^ 2 ∂ν := fun F => cont_integral_update ν i (F.continuous.pow 2)
  rw [hup, hup, ← integral_const_mul]
  refine integral_mono (int_c ν (cF _)) ((int_c ν (cF _)).const_mul _) fun z => ?_
  let φ : C(G, ℝ) := ⟨fun x => f (update z i x), f.continuous.comp (cu i z)⟩
  have e : ∀ v, onLink ν k i f (update z i v) = act ν k φ v := fun v => by
    rw [act_apply]
    show ∫ g, k (update z i v i, g) * f (update (update z i v) i g) ∂ν = _
    simp only [update_self, update_idem]; rfl
  simp only [e]
  exact h φ

variable (ν) in
/-- The kernels on the links of a list. -/
def onLinks (k : I → C(G × G, ℝ)) : List I → C(I → G, ℝ) → C(I → G, ℝ)
  | [], f => f
  | i :: l, f => onLink ν (k i) i (onLinks k l f)

theorem nrm_onLinks {k : I → C(G × G, ℝ)} {c : I → ℝ} (h : ∀ i, Con ν (k i) (c i)) (f : C(I → G, ℝ)) : ∀ l : List I, nrm ν (onLinks ν k l f) ≤ ((l.map c).prod) ^ 2 * nrm ν f
  | [] => by simp [onLinks]
  | i :: l => by
    refine (nrm_onLink (h i) i _).trans ?_
    rw [List.map_cons, List.prod_cons, mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (nrm_onLinks h f l) (sq_nonneg _)

theorem onLinks_list (k : I → C(G × G, ℝ)) (f : C(I → G, ℝ)) : ∀ (l : List I), l.Nodup → ∀ z, onLinks ν k l f z = ∫ y, (∏ i ∈ l.toFinset, k i (z i, y i)) * f (fun i => if i ∈ l then y i else z i) ∂pr ν I
  | [], _, z => by simp [onLinks]
  | i :: l, hl, z => by
    obtain ⟨hi, hl'⟩ := List.nodup_cons.1 hl
    have hu : ∀ j, Continuous fun p : (I → G) × G => update z i p.2 j := fun j => (continuous_apply j).comp ((cu i z).comp continuous_snd)
    have hc : Continuous fun p : (I → G) × G => k i (z i, p.2) * ((∏ j ∈ l.toFinset, k j (update z i p.2 j, p.1 j)) * f (fun j => if j ∈ l then p.1 j else update z i p.2 j)) := by
      refine ((k i).continuous.comp (continuous_const.prodMk continuous_snd)).mul ((continuous_finsetProd _ fun j _ => (k j).continuous.comp ((hu j).prodMk ((continuous_apply j).comp continuous_fst))).mul (f.continuous.comp (continuous_pi fun j => ?_)))
      by_cases h : j ∈ l
      · simp only [h, if_true]; exact (continuous_apply j).comp continuous_fst
      · simp only [h, if_false]; exact hu j
    have hF : Continuous fun y : I → G => (∏ j ∈ (i :: l).toFinset, k j (z j, y j)) * f (fun j => if j ∈ i :: l then y j else z j) := by
      refine (continuous_finsetProd _ fun j _ => (k j).continuous.comp (continuous_const.prodMk (continuous_apply j))).mul (f.continuous.comp (continuous_pi fun j => ?_))
      by_cases h : j ∈ i :: l
      · simp only [h, if_true]; exact continuous_apply j
      · simp only [h, if_false]; exact continuous_const
    have e : ∀ (y : I → G) (g : G), (∏ j ∈ (i :: l).toFinset, k j (z j, update y i g j)) * f (fun j => if j ∈ i :: l then update y i g j else z j) =
        k i (z i, g) * ((∏ j ∈ l.toFinset, k j (update z i g j, y j)) * f (fun j => if j ∈ l then y j else update z i g j)) := fun y g => by
      have e1 : ∏ j ∈ (i :: l).toFinset, k j (z j, update y i g j) = k i (z i, g) * ∏ j ∈ l.toFinset, k j (update z i g j, y j) := by
        rw [List.toFinset_cons, Finset.prod_insert (fun h => hi (List.mem_toFinset.1 h)), update_self]
        congr 1
        refine Finset.prod_congr rfl fun j hj => ?_
        have hji : j ≠ i := by rintro rfl; exact hi (List.mem_toFinset.1 hj)
        rw [update_of_ne hji, update_of_ne hji]
      have e2 : (fun j => if j ∈ i :: l then update y i g j else z j) = fun j => if j ∈ l then y j else update z i g j := by
        funext j
        by_cases hj : j = i
        · subst hj; simp [hi]
        · simp [hj]
      rw [e1, e2, mul_assoc]
    rw [YMIRBasin.ConcreteLink.integral_pi_update (fun _ : I => ν) _ (int_c ν hF) i]
    simp only [e]
    rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    show ∫ g, k i (z i, g) * onLinks ν k l f (update z i g) ∂ν = _
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only
    rw [integral_const_mul, onLinks_list k f l hl']

/-- The product of the kernels of the links. -/
def tens (k : I → C(G × G, ℝ)) : C((I → G) × (I → G), ℝ) :=
  ⟨fun p => ∏ i, k i (p.1 i, p.2 i), continuous_finsetProd _ fun i _ => (k i).continuous.comp (((continuous_apply i).comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))⟩

/-- **A product of kernels contracts by the product of the factors.** -/
theorem con_tens {k : I → C(G × G, ℝ)} {c : I → ℝ} (h : ∀ i, Con ν (k i) (c i)) : Con (pr ν I) (tens k) (∏ i, c i) := fun φ => by
  have e : ∀ z, act (pr ν I) (tens k) φ z = onLinks ν k Finset.univ.toList φ z := fun z => by
    rw [act_apply, onLinks_list k φ _ (Finset.nodup_toList _)]
    simp only [Finset.mem_toList, Finset.mem_univ, if_true, Finset.toList_toFinset]; rfl
  simp only [e]
  have h1 := nrm_onLinks h φ Finset.univ.toList
  rw [Finset.prod_map_toList] at h1
  exact h1

/-- The kernel `1` is the mean. -/
theorem con_unit : Con ν (ContinuousMap.const (G × G) 1) 1 := fun φ => by
  have e : ∀ x, act ν (ContinuousMap.const (G × G) 1) φ x = ∫ y, φ y ∂ν := fun x => by
    rw [act_apply]
    exact integral_congr_ae (Eventually.of_forall fun y => one_mul _)
  simp only [e]
  rw [integral_const, one_pow, one_mul]
  simpa using RH.SlicePath.sq_integral_le (μ := ν) φ.continuous

/-- The kernel of one link, turned on both sides, without the constant. -/
def turnK (w : C(G, ℝ)) (a b : G) : C(G × G, ℝ) := ⟨fun p => w (a * p.2 * b * p.1⁻¹) - 1, (w.continuous.comp (((continuous_const.mul continuous_snd).mul continuous_const).mul continuous_fst.inv)).sub continuous_const⟩

/-- **Without the constant every function pays the letter of the link.** -/
theorem con_turn {w : C(G, ℝ)} {u : ℝ} (hw : ∫ g, w g ∂ν = 1) (h : One ν w u) (a b : G) : Con ν (turnK w a b) u := fun φ => by
  let φ' : C(G, ℝ) := ⟨fun g => φ (a⁻¹ * g * b⁻¹), φ.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)⟩
  have tr : ∀ F : G → ℝ, ∫ g, F (a⁻¹ * g * b⁻¹) ∂ν = ∫ g, F g ∂ν := fun F =>
    (integral_mul_left_eq_self (μ := ν) (fun g => F (g * b⁻¹)) a⁻¹).trans (integral_mul_right_eq_self (μ := ν) F b⁻¹)
  set m := ∫ g, φ' g ∂ν with hm
  let ψ : C(G, ℝ) := φ' - ContinuousMap.const G m
  have hψ : ∀ x, ψ x = φ' x - m := fun x => rfl
  have h0 : ∫ x, ψ x ∂ν = 0 := by
    simp only [hψ]; rw [integral_sub (ig ν φ'.continuous) (integrable_const _)]; simp [hm]
  have ci : ∀ (θ : C(G, ℝ)) (x : G), Integrable (fun g => w g * θ (g * x)) ν := fun θ x => ig ν (w.continuous.mul (θ.continuous.comp (continuous_id.mul continuous_const)))
  have e : ∀ x, act ν (turnK w a b) φ x = ∫ g, w g * ψ (g * x) ∂ν := fun x => by
    have e1 : act ν (turnK w a b) φ x = ∫ g, (w g - 1) * φ' (g * x) ∂ν := by
      rw [act_apply, ← tr fun y => turnK w a b (x, y) * φ y, ← integral_mul_right_eq_self (μ := ν) _ x]
      refine integral_congr_ae (Eventually.of_forall fun g => ?_)
      show (w (a * (a⁻¹ * (g * x) * b⁻¹) * b * x⁻¹) - 1) * φ (a⁻¹ * (g * x) * b⁻¹) = (w g - 1) * φ (a⁻¹ * (g * x) * b⁻¹)
      congr 3; group
    have e2 : ∀ g, (w g - 1) * φ' (g * x) = w g * φ' (g * x) - φ' (g * x) := fun g => by ring
    have e3 : ∀ g, w g * ψ (g * x) = w g * φ' (g * x) - m * w g := fun g => by rw [hψ]; ring
    have i0 : Integrable (fun g => φ' (g * x)) ν := ig ν (φ'.continuous.comp (continuous_id.mul continuous_const))
    rw [e1]
    simp only [e2, e3]
    rw [integral_sub (ci φ' x) i0, integral_sub (ci φ' x) ((ig ν w.continuous).const_mul m), integral_const_mul, hw, mul_one, integral_mul_right_eq_self (μ := ν) (fun g => φ' g) x]
  simp only [e]
  refine (h ψ h0).trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg u))
  have e4 : ∫ x, φ x ^ 2 ∂ν = ∫ x, φ' x ^ 2 ∂ν := (tr fun g => φ g ^ 2).symm
  have e5 : ∀ x, ψ x ^ 2 = φ' x ^ 2 - 2 * m * φ' x + m ^ 2 := fun x => by rw [hψ]; ring
  have i1 : Integrable (fun x => φ' x ^ 2) ν := ig ν (φ'.continuous.pow 2)
  have i2 : Integrable (fun x => 2 * m * φ' x) ν := (ig ν φ'.continuous).const_mul _
  have i12 : Integrable (fun x => φ' x ^ 2 - 2 * m * φ' x) ν := i1.sub i2
  rw [e4]
  simp only [e5]
  rw [integral_add i12 (integrable_const _), integral_sub i1 i2, integral_const_mul, ← hm]
  simp
  nlinarith [sq_nonneg m]

end links

end RH.ColourClimb

end
