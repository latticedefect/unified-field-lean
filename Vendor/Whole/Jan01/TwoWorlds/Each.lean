import Vendor.Whole.Dec24.GravityLaw.ManyPoints.FreeEvolution
import Vendor.Whole.Jan01.TwoWorlds.Clocks

/-!
# Tables side by side are a world, and its warm state is the warm states side by side

**In plain words.** The tree has the space of `N` tables (`HN N`), its basis of products (`prodBasis`) and the clock that runs each table on its own (`tensorU`, `manyFlow`). Here an observable of each table is read in the whole, the whole is shown to be a world
in the sense of the front page, and its warm state is found: what each table would show alone, multiplied. Seen from one table, the others are not there.

* `each a`: the observable `a 0` on the first table, `a 1` on the second, and so on. `each_mul`, `each_star`, `each_one`, `each_jump`. `onT i a`: the observable `a` of the table `i` alone.
* `clock_beside`: the clock of each table on its own turns the products at the sum of the energies.
* **`beside`**: `N` tables with any levels and energies, side by side, are a `World`. **`tables`**: the uncoupled tables of gravity, with the tree's own clock `manyFlow`.
* **`therm_each`**: the mean of `each a` in the warm state is the product of the means, and the sum `Z` is the product of the sums. **`therm_onT`**: the warm state seen from one table is that table's warm state.

Used by name: `HN`, `prodVec`, `slot`, `prodBasis`, `tensorU`, `tensorU_prodVec`, `ext_prod`, `manyFlow`, `manyFlow_waveBasis`, `freqOf`, `freqN` (`Dec24/GravityLaw/ManyPoints`). That `Z` is a power for equal tables is `RH.GravityLaw.CircleBox.hasSum_evN`.

**What it is not.** Finitely many tables.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwoWorlds

open Complex Set Filter RH.ThermalFlow RH.LeadJoins RH.FrontPage RH.GravityLaw.ManyPoints RH.BilliardBound

open scoped Topology InnerProductSpace ComplexOrder

variable {N : ℕ} {κ : Type*}

/-! ## 1. An observable for each table -/

theorem prodVec_smul (c : Fin N → ℂ) (f : Fin N → H) : prodVec (fun i => c i • f i) = (∏ i, c i) • prodVec f := by
  refine MeasureTheory.Lp.ext ?_
  filter_upwards [prodVec_ae_of (fun i => c i • f i) fun i => MeasureTheory.Lp.coeFn_smul _ _, prodVec_ae f,
    MeasureTheory.Lp.coeFn_smul (∏ i, c i) (prodVec f)] with z a b d
  rw [a, d, Pi.smul_apply, b, smul_eq_mul, ← Finset.prod_mul_distrib]
  rfl

theorem exists_one (i : Fin N) (b : H →L[ℂ] H) : ∃ T : HN N →L[ℂ] HN N, ∀ f, T (prodVec f) = prodVec (Function.update f i (b (f i))) := by
  let S : Submodule ℂ (H →L[ℂ] H) :=
    { carrier := {b | ∃ T : HN N →L[ℂ] HN N, ∀ f, T (prodVec f) = prodVec (Function.update f i (b (f i)))}
      zero_mem' := ⟨0, fun f => by rw [← slot_apply, zero_apply, zero_apply, map_zero]⟩
      add_mem' := by
        rintro a b ⟨A, hA⟩ ⟨B, hB⟩
        exact ⟨A + B, fun f => by rw [← slot_apply, add_apply, add_apply, map_add, hA, hB]; rfl⟩
      smul_mem' := by
        rintro c b ⟨B, hB⟩
        exact ⟨c • B, fun f => by rw [← slot_apply, smul_apply, smul_apply, map_smul, hB]; rfl⟩ }
  have h : Submodule.span ℂ (unitary (H →L[ℂ] H) : Set (H →L[ℂ] H)) ≤ S := Submodule.span_le.2 fun u hu => by
    refine ⟨(tensorU (Function.update 1 i (Unitary.linearIsometryEquiv ⟨u, hu⟩))).toContinuousLinearEquiv.toContinuousLinearMap, fun f => ?_⟩
    show tensorU _ (prodVec f) = _
    rw [tensorU_prodVec]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; rw [Function.update_self, Function.update_self]; rfl
    · rw [Function.update_of_ne hk, Function.update_of_ne hk]; rfl
  rw [CStarAlgebra.span_unitary] at h
  exact h trivial

theorem exists_each (a : Fin N → (H →L[ℂ] H)) : ∃ T : HN N →L[ℂ] HN N, ∀ f, T (prodVec f) = prodVec fun i => a i (f i) := by
  have key : ∀ s : Finset (Fin N), ∃ T : HN N →L[ℂ] HN N, ∀ f, T (prodVec f) = prodVec fun i => if i ∈ s then a i (f i) else f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, fun f => by simp⟩
    | insert k s hk ih =>
      obtain ⟨T, hT⟩ := ih
      obtain ⟨A, hA⟩ := exists_one k (a k)
      refine ⟨A * T, fun f => ?_⟩
      rw [mul_apply_eq_comp, hT, hA]
      congr 1
      funext i
      by_cases hi : i = k
      · subst hi; simp [hk]
      · rw [Function.update_of_ne hi]; simp [hi]
  obtain ⟨T, hT⟩ := key Finset.univ
  exact ⟨T, fun f => by rw [hT]; simp⟩

/-- **The observable `a i` on the table `i`, for every table at once.** -/
def each (a : Fin N → (H →L[ℂ] H)) : HN N →L[ℂ] HN N := (exists_each a).choose

theorem each_prodVec (a : Fin N → (H →L[ℂ] H)) (f : Fin N → H) : each a (prodVec f) = prodVec fun i => a i (f i) := (exists_each a).choose_spec f

/-- Two operators equal on the products of a basis are equal. -/
theorem op_ext (b : Fin N → HilbertBasis κ ℂ H) {S T : HN N →L[ℂ] HN N} (h : ∀ J : Fin N → κ, S (prodVec fun i => b i (J i)) = T (prodVec fun i => b i (J i))) : S = T := by
  refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2 (prodBasis b).dense_span) ?_
  rintro _ ⟨J, rfl⟩
  rw [prodBasis_apply, h]

theorem each_unique {a : Fin N → (H →L[ℂ] H)} {T : HN N →L[ℂ] HN N} (h : ∀ f, T (prodVec f) = prodVec fun i => a i (f i)) : T = each a :=
  op_ext (fun _ => exists_basis.choose_spec.choose) fun J => by rw [h, each_prodVec]

theorem each_mul (a b : Fin N → (H →L[ℂ] H)) : each (fun i => a i * b i) = each a * each b :=
  (each_unique fun f => by rw [mul_apply_eq_comp, each_prodVec, each_prodVec]; rfl).symm

theorem each_one : each (fun _ : Fin N => (1 : H →L[ℂ] H)) = 1 := (each_unique fun _ => rfl).symm

theorem each_star (a : Fin N → (H →L[ℂ] H)) : each (fun i => star (a i)) = star (each a) :=
  (each_unique fun f => ext_prod (fun _ => exists_basis.choose_spec.choose) fun J => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, each_prodVec, inner_prodVec, inner_prodVec]
    exact Finset.prod_congr rfl fun i _ => by rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]).symm

/-- A jump on each table is a jump of the whole. -/
theorem each_jump (b : Fin N → HilbertBasis κ ℂ H) (J K : Fin N → κ) : each (fun i => jump (b i) (J i) (K i)) = jump (prodBasis b) J K :=
  (each_unique fun f => by
    rw [jump_apply, prodBasis_apply, prodBasis_apply, inner_prodVec, ← prodVec_smul]
    rfl).symm

/-- **The observable `a` of the table `i`**, the others not looked at. -/
def onT (i : Fin N) (a : H →L[ℂ] H) : HN N →L[ℂ] HN N := each (Pi.mulSingle i a)

/-! ## 2. The clocks -/

theorem clock_beside {b : Fin N → HilbertBasis κ ℂ H} {F : Fin N → κ → ℝ} {V : Fin N → ℝ → H ≃ₗᵢ[ℂ] H} (hV : ∀ i, Clock (b i) (F i) (V i)) :
    Clock (prodBasis b) (fun J => ∑ i, F i (J i)) fun t => tensorU fun i => V i t := fun t J => by
  rw [prodBasis_apply, tensorU_prodVec]
  have h1 : (fun i => V i t (b i (J i))) = fun i => exp (I * t * F i (J i)) • b i (J i) := funext fun i => hV i t (J i)
  rw [h1, prodVec_smul, ← Complex.exp_sum]
  congr 2
  push_cast
  rw [Finset.mul_sum]

/-- **Tables side by side are a world**: any levels and energies for each, the energies added, each with its own clock. -/
def beside {κ : Type} [Nonempty κ] (b : Fin N → HilbertBasis κ ℂ H) (F : Fin N → κ → ℝ) : World.{0, 0} where
  Level := Fin N → κ
  Space := HN N
  level := prodBasis b
  energy J := ∑ i, F i (J i)
  clock t := tensorU fun i => (exists_clock (b i) (F i)).choose t
  turns := clock_beside fun i => (exists_clock (b i) (F i)).choose_spec

/-- **The uncoupled tables of gravity are a world with the tree's own clock** `manyFlow`, run backwards: there the phase of a wave is `e^{−iγτ}`. -/
def tables (T : WaveSystem ℕ) (N : ℕ) : World.{0, 0} where
  Level := Fin N → ℕ
  Space := HN N
  level := T.waveBasis N
  energy := freqN T N
  clock t := manyFlow T N (-t)
  turns t J := by
    rw [manyFlow_waveBasis]; congr 2; push_cast; ring

/-! ## 3. The warm state -/

/-- A product of sums is the sum over the choices, one sum for each table. -/
theorem hasSum_choices {n : ℕ} (x : Fin n → κ → ℂ) (hx : ∀ i, Summable fun k => ‖x i k‖) :
    (Summable fun s : Fin n → κ => ‖∏ i, x i (s i)‖) ∧ HasSum (fun s : Fin n → κ => ∏ i, x i (s i)) (∏ i, ∑' k, x i k) := by
  induction n with
  | zero =>
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    simp
  | succ n ih =>
    have ih := ih (fun i => x i.succ) fun i => hx i.succ
    have e : ∀ q : κ × (Fin n → κ), ∏ i, x i (Fin.consEquiv (fun _ : Fin (n + 1) => κ) q i) = x 0 q.1 * ∏ i, x i.succ (q.2 i) := fun q => by
      rw [Fin.prod_univ_succ]; rfl
    have s1 : Summable fun q : κ × (Fin n → κ) => ‖x 0 q.1 * ∏ i, x i.succ (q.2 i)‖ := by
      simp only [norm_mul]
      exact (hx 0).mul_of_nonneg ih.1 (fun _ => norm_nonneg _) fun _ => norm_nonneg _
    constructor
    · rw [← (Fin.consEquiv fun _ : Fin (n + 1) => κ).summable_iff]
      refine s1.congr fun q => ?_
      rw [Function.comp_apply, e]
    · rw [← (Fin.consEquiv fun _ : Fin (n + 1) => κ).hasSum_iff, Fin.prod_univ_succ]
      refine ((hx 0).of_norm.hasSum.mul ih.2 s1.of_norm).congr_fun fun q => ?_
      rw [Function.comp_apply, e]

section warm

variable (b : Fin N → HilbertBasis κ ℂ H) (F : Fin N → κ → ℝ) {β : ℝ}

theorem wt_sum (J : Fin N → κ) : wt (fun J : Fin N → κ => ∑ i, F i (J i)) β J = ∏ i, wt (F i) β (J i) := by
  simp only [wt]
  rw [← Real.exp_sum, Finset.mul_sum, Finset.sum_neg_distrib]

/-- **The sum `Z` of the whole is the product of the sums.** -/
theorem part_each (h : ∀ i, Summable (wt (F i) β)) :
    Summable (wt (fun J : Fin N → κ => ∑ i, F i (J i)) β) ∧ part (fun J : Fin N → κ => ∑ i, F i (J i)) β = ∏ i, part (F i) β := by
  have k := (hasSum_choices (fun i k => (wt (F i) β k : ℂ)) fun i => (h i).congr fun k => by
    rw [Complex.norm_real, Real.norm_of_nonneg (wt_pos _ _ _).le]).2
  have e : (fun J : Fin N → κ => ∏ i, (wt (F i) β (J i) : ℂ)) = fun J => ((wt (fun J : Fin N → κ => ∑ i, F i (J i)) β J : ℝ) : ℂ) :=
    funext fun J => by rw [wt_sum]; push_cast; rfl
  have e2 : ∏ i, ∑' k, (wt (F i) β k : ℂ) = ((∏ i, part (F i) β : ℝ) : ℂ) := by push_cast [part]; rfl
  rw [e, e2, Complex.hasSum_ofReal] at k
  exact ⟨k.summable, k.tsum_eq⟩

/-- **The warm state of the whole is the warm states side by side.** -/
theorem therm_each (h : ∀ i, Summable (wt (F i) β)) (hZ : Summable (wt (fun J : Fin N → κ => ∑ i, F i (J i)) β)) (a : Fin N → (H →L[ℂ] H)) :
    therm (prodBasis b) (fun J => ∑ i, F i (J i)) β hZ (each a) = ∏ i, therm (b i) (F i) β (h i) (a i) := by
  have k := (hasSum_choices (fun i k => (wt (F i) β k : ℂ) * ⟪b i k, a i (b i k)⟫_ℂ) fun i => (diag_summable (b i) (h i) (a i)).norm).2
  have e : ∀ J : Fin N → κ, (wt (fun J : Fin N → κ => ∑ i, F i (J i)) β J : ℂ) * ⟪prodBasis b J, each a (prodBasis b J)⟫_ℂ =
      ∏ i, (wt (F i) β (J i) : ℂ) * ⟪b i (J i), a i (b i (J i))⟫_ℂ := fun J => by
    rw [wt_sum, prodBasis_apply, each_prodVec, inner_prodVec, Finset.prod_mul_distrib]; push_cast; rfl
  simp only [therm_apply, e]
  rw [k.tsum_eq, (part_each F h).2, Finset.prod_div_distrib]
  push_cast; rfl

/-- **Seen from one table, the others are not there.** -/
theorem therm_onT [Nonempty κ] (h : ∀ i, Summable (wt (F i) β)) (hZ : Summable (wt (fun J : Fin N → κ => ∑ i, F i (J i)) β)) (i : Fin N) (a : H →L[ℂ] H) :
    therm (prodBasis b) (fun J => ∑ i, F i (J i)) β hZ (onT i a) = therm (b i) (F i) β (h i) a := by
  classical
  rw [onT, therm_each b F h hZ, Finset.prod_eq_single i (fun k _ hk => by rw [Pi.mulSingle_eq_of_ne hk, (therm_state (b k) (h k)).one])
    fun hn => absurd (Finset.mem_univ i) hn, Pi.mulSingle_eq_same]

end warm

end RH.TwoWorlds
