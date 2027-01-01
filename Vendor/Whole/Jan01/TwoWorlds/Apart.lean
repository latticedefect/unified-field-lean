import Vendor.Whole.Jan01.TwoWorlds.Each
import Vendor.Whole.Jan01.TwoWorlds.Diagonal

/-!
# When are tables in the warmth independent? Exactly when they do not act on each other

**In plain words.** Keep `N` tables warm together and look at all of them. If they do not act on each other, what one shows says nothing of the others. The converse is the theorem: if in the warm state at one single temperature nothing that is seen on one table says anything of the
others, then the clock of the whole is a clock for each table and no more.

* `Apart φ`: in the state `φ` the mean of an observable for each table is the product of the means.
* `see i φ`: the state `φ` seen from the table `i`; `see_state`: it is a state.
* `apart_of_clock`, `sees_of_clock`: tables with a clock each are independent, and each one seen alone is in its own warm state.
* **`apart_iff`**: any world whose space is that of `N` tables, with any levels and energies. Its warm state at the temperature `1/β` is `Apart` iff its clock is `tensorU` of `N` clocks, one for each table.

**What it teaches.** With `heat_fixes_clock`: the warm state holds the whole law of motion, also the question who acts on whom. One temperature is enough.

**What it is not.** It is for the warm state. The state of lowest energy can be a product though the tables act on each other.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TwoWorlds

open Complex Set Filter RH.ThermalFlow RH.LeadJoins RH.CascadeScout RH.GravityLaw.ManyPoints RH.BilliardBound

open scoped Topology InnerProductSpace ComplexOrder

variable {N : ℕ} {κ : Type*}

/-- **Nothing seen on one table says anything of the others.** -/
def Apart (φ : (HN N →L[ℂ] HN N) →ₗ[ℂ] ℂ) : Prop := ∀ a : Fin N → (H →L[ℂ] H), φ (each a) = ∏ i, φ (onT i (a i))

/-! ## 1. One table seen in the whole -/

theorem onT_prodVec (i : Fin N) (a : H →L[ℂ] H) (f : Fin N → H) : onT i a (prodVec f) = slot f i (a (f i)) := by
  rw [onT, each_prodVec, slot_apply]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk; rw [Pi.mulSingle_eq_same, Function.update_self]
  · rw [Pi.mulSingle_eq_of_ne hk, Function.update_of_ne hk]; rfl

/-- **The state `φ` seen from the table `i`.** -/
def see (i : Fin N) (φ : (HN N →L[ℂ] HN N) →ₗ[ℂ] ℂ) : (H →L[ℂ] H) →ₗ[ℂ] ℂ where
  toFun a := φ (onT i a)
  map_add' a b := by
    rw [← map_add]; congr 1
    refine op_ext (fun _ => exists_basis.choose_spec.choose) fun J => ?_
    rw [add_apply, onT_prodVec, onT_prodVec, onT_prodVec, add_apply, map_add]
  map_smul' c a := by
    rw [RingHom.id_apply, ← map_smul]; congr 1
    refine op_ext (fun _ => exists_basis.choose_spec.choose) fun J => ?_
    rw [smul_apply, onT_prodVec, onT_prodVec, smul_apply, map_smul]

theorem see_apply (i : Fin N) (φ : (HN N →L[ℂ] HN N) →ₗ[ℂ] ℂ) (a : H →L[ℂ] H) : see i φ a = φ (onT i a) := rfl

theorem onT_mul (i : Fin N) (a b : H →L[ℂ] H) : onT i (a * b) = onT i a * onT i b := by
  rw [onT, onT, onT, ← each_mul, Pi.mulSingle_mul]; rfl

theorem onT_star (i : Fin N) (a : H →L[ℂ] H) : onT i (star a) = star (onT i a) := by
  rw [onT, onT, ← each_star]
  congr 1
  funext k
  by_cases hk : k = i
  · subst hk; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
  · rw [Pi.mulSingle_eq_of_ne hk, Pi.mulSingle_eq_of_ne hk, star_one]

theorem onT_one (i : Fin N) : onT i (1 : H →L[ℂ] H) = 1 := by rw [onT, Pi.mulSingle_one]; exact each_one

theorem onT_jump [DecidableEq κ] (b : Fin N → HilbertBasis κ ℂ H) (i : Fin N) (k : κ) (J : Fin N → κ) :
    onT i (jump (b i) k k) * jump (prodBasis b) J J = if J i = k then jump (prodBasis b) J J else 0 := by
  have h : onT i (jump (b i) k k) (prodBasis b J) = if J i = k then prodBasis b J else 0 := by
    rw [prodBasis_apply, onT_prodVec, jump_apply, inner_e, map_smul]
    by_cases hk : J i = k
    · subst hk; rw [if_pos rfl, if_pos rfl, one_smul, slot_apply, Function.update_eq_self_iff.2 rfl]
    · rw [if_neg (Ne.symm hk), if_neg hk, zero_smul]
  ext x
  rw [mul_apply_eq_comp, jump_apply, map_smul, h]
  split_ifs
  · rw [jump_apply]
  · rw [smul_zero]; rfl

/-- **Seen from one table it is a state.** -/
theorem see_state {b : Fin N → HilbertBasis κ ℂ H} {φ : (HN N →L[ℂ] HN N) →ₗ[ℂ] ℂ} (hφ : NState (prodBasis b) φ) (i : Fin N) : NState (b i) (see i φ) where
  pos a := by rw [see_apply, onT_mul, onT_star]; exact hφ.pos _
  one := by rw [see_apply, onT_one]; exact hφ.one
  normal := by
    classical
    have h := hφ.normal.tsum_fiberwise fun J : Fin N → κ => J i
    refine h.congr_fun fun k => ?_
    have h1 := hφ.right (onT i (jump (b i) k k))
    rw [see_apply, ← h1.tsum_eq]
    refine Eq.trans ?_ (tsum_subtype ((fun J : Fin N → κ => J i) ⁻¹' {k}) fun J => φ (jump (prodBasis b) J J)).symm
    refine tsum_congr fun J => ?_
    rw [onT_jump]
    by_cases hk : J i = k
    · rw [if_pos hk, indicator_of_mem (by exact hk)]
    · rw [if_neg hk, indicator_of_notMem (by exact hk), map_zero]

/-! ## 2. Listing a basis of the table by the numbers -/

theorem separable_table : TopologicalSpace.SeparableSpace H := by
  have h2 : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : SecondCountableTopology (MeasureTheory.Lp ℂ 2 muT) := inferInstance
  exact inferInstanceAs (TopologicalSpace.SeparableSpace (MeasureTheory.Lp ℂ 2 muT))

theorem exists_listed {ι : Type*} (v : HilbertBasis ι ℂ H) : ∃ (g : ℕ ≃ ι) (w : HilbertBasis ℕ ℂ H), ∀ n, w n = v (g n) := by
  have := separable_table
  have h1 : Countable ι := countable_of_orthonormal v.orthonormal
  have h2 : Infinite ι := by
    by_contra h
    have hf : Finite ι := not_infinite_iff_finite.1 h
    have := Fintype.ofFinite ι
    exact not_finiteDimensional_H (Module.Basis.finiteDimensional_of_finite v.toOrthonormalBasis.toBasis)
  obtain ⟨g⟩ : Nonempty (ℕ ≃ ι) := nonempty_equiv_of_countable
  have hd : ⊤ ≤ (Submodule.span ℂ (range fun n => v (g n))).topologicalClosure := by
    have : range (fun n => v (g n)) = range v := g.surjective.range_comp _
    rw [this, v.dense_span]
  exact ⟨g, HilbertBasis.mk (v.orthonormal.comp _ g.injective) hd, fun n => congrFun (HilbertBasis.coe_mk _ hd) n⟩

/-! ## 3. The theorem -/

/-- If the sum of the whole is finite, so is the sum of each table. -/
theorem summable_sides {F : Fin N → κ → ℝ} [Nonempty κ] {β : ℝ} (h : Summable (wt (fun J : Fin N → κ => ∑ i, F i (J i)) β)) (i : Fin N) : Summable (wt (F i) β) := by
  let J0 : Fin N → κ := fun _ => Classical.arbitrary κ
  have h1 := h.comp_injective (Function.update_injective J0 i)
  have h2 : ∀ k, wt (fun J : Fin N → κ => ∑ i, F i (J i)) β (Function.update J0 i k) = wt (F i) β k * ∏ j ∈ Finset.univ.erase i, wt (F j) β (J0 j) := fun k => by
    rw [wt_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have hp : 0 < ∏ j ∈ Finset.univ.erase i, wt (F j) β (J0 j) := Finset.prod_pos fun j _ => wt_pos _ _ _
  exact (summable_mul_right_iff hp.ne').1 (h1.congr fun k => h2 k)

variable {ι : Type*} [Nonempty ι] {e : HilbertBasis ι ℂ (HN N)} {E : ι → ℝ} {U : ℝ → HN N ≃ₗᵢ[ℂ] HN N} {β : ℝ}

/-- Tables that do not act on each other are independent in the warmth. -/
theorem apart_of_clock [Nonempty κ] (hU : Clock e E U) (hβ : 0 < β) (hZ : Summable (wt E β)) {b : Fin N → HilbertBasis κ ℂ H} {F : Fin N → κ → ℝ}
    (h : Clock (prodBasis b) (fun J => ∑ i, F i (J i)) U) : Apart (therm e E β hZ) := by
  obtain ⟨hZ', k⟩ := (kms_iff h hβ (therm_other hZ (prodBasis b))).1 (therm_kms hU hβ hZ)
  intro a
  rw [k, therm_each b F (summable_sides hZ')]
  exact Finset.prod_congr rfl fun i _ => (therm_onT b F (summable_sides hZ') hZ' i (a i)).symm

/-- And each table, seen alone, is in its own warm state. -/
theorem sees_of_clock [Nonempty κ] (hU : Clock e E U) (hβ : 0 < β) (hZ : Summable (wt E β)) {b : Fin N → HilbertBasis κ ℂ H} {F : Fin N → κ → ℝ}
    (h : Clock (prodBasis b) (fun J => ∑ i, F i (J i)) U) (i : Fin N) : ∃ hi : Summable (wt (F i) β), see i (therm e E β hZ) = therm (b i) (F i) β hi := by
  obtain ⟨hZ', k⟩ := (kms_iff h hβ (therm_other hZ (prodBasis b))).1 (therm_kms hU hβ hZ)
  refine ⟨summable_sides hZ' i, LinearMap.ext fun a => ?_⟩
  rw [see_apply, k, therm_onT b F (summable_sides hZ') hZ' i a]

/-- **In the warmth, independent means not acting on each other.** -/
theorem apart_iff [NeZero N] (hU : Clock e E U) (hβ : 0 < β) (hZ : Summable (wt E β)) :
    Apart (therm e E β hZ) ↔ ∃ (b : Fin N → HilbertBasis ℕ ℂ H) (F : Fin N → ℕ → ℝ) (V : Fin N → ℝ → H ≃ₗᵢ[ℂ] H),
      (∀ i, Clock (b i) (F i) (V i)) ∧ ∀ t, U t = tensorU fun i => V i t := by
  classical
  constructor
  swap
  · rintro ⟨b, F, V, hV, h⟩
    refine apart_of_clock hU hβ hZ (b := b) (F := F) fun t J => ?_
    rw [h]; exact clock_beside hV t J
  intro h
  obtain ⟨χ, hχ⟩ : ∃ χ, χ = therm e E β hZ := ⟨_, rfl⟩
  -- a basis for each table on which the state seen from it is a list of weights
  have h1 : ∀ i : Fin N, ∃ b : HilbertBasis ℕ ℂ H, ∀ j k, j ≠ k → see i χ (jump b j k) = 0 := fun i => by
    have hs : NState (prodBasis fun _ : Fin N => exists_basis.choose_spec.choose) χ := by rw [hχ]; exact therm_other hZ _
    obtain ⟨ι', v, hv⟩ := exists_diagonal (see_state hs i)
    obtain ⟨g, w, hw⟩ := exists_listed v
    refine ⟨w, fun j k hjk => ?_⟩
    have := hv (g j) (g k) (g.injective.ne hjk)
    rwa [jump, ← hw, ← hw] at this
  choose b hb using h1
  have h2 : ∀ J K, χ (jump (prodBasis b) J K) = ∏ i, see i χ (jump (b i) (J i) (K i)) := fun J K => by
    rw [← each_jump, hχ, h]; rfl
  have off : ∀ J K, J ≠ K → therm e E β hZ (jump (prodBasis b) J K) = 0 := fun J K hJK => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hJK
    rw [← hχ, h2]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hb i _ _ hi)
  -- the weights of each table are positive
  have pos : ∀ i k, 0 < (see i χ (jump (b i) k k)).re ∧ (see i χ (jump (b i) k k)).im = 0 := fun i k => by
    have e1 : jump (b i) k k = star (jump (b i) k k) * jump (b i) k k := by rw [star_jump, jump_mul_jump]
    have hne : onT i (jump (b i) k k) ≠ 0 := fun h0 => by
      have h3 := onT_jump b i k fun _ => k
      rw [h0, zero_mul, if_pos rfl] at h3
      have h4 := congrArg (fun T : HN N →L[ℂ] HN N => T (prodBasis b fun _ => k)) h3
      simp only [jump_apply, inner_e, if_pos, one_smul] at h4
      exact (prodBasis b).orthonormal.ne_zero _ h4.symm
    rw [e1, see_apply, onT_mul, onT_star, hχ]
    exact ⟨therm_faithful hZ hne, (Complex.nonneg_iff.1 ((therm_state e hZ).pos _)).2.symm⟩
  have hp := part_pos hZ
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  let F : Fin N → ℕ → ℝ := fun i k => -((Real.log (see i χ (jump (b i) k k)).re + Real.log (part E β) / N) / β)
  have hw : ∀ J, -(Real.log ((therm e E β hZ (jump (prodBasis b) J J)).re * part E β) / β) = ∑ i, F i (J i) := fun J => by
    have h3 : (therm e E β hZ (jump (prodBasis b) J J)).re = ∏ i, (see i χ (jump (b i) (J i) (J i))).re := by
      rw [← hχ, h2, ← ofReal_re (∏ i, (see i χ (jump (b i) (J i) (J i))).re)]
      congr 1
      push_cast
      exact Finset.prod_congr rfl fun i _ => Complex.ext rfl (by rw [(pos i _).2, ofReal_im])
    rw [h3, Real.log_mul (Finset.prod_pos fun i _ => (pos i _).1).ne' hp.ne', Real.log_prod fun i _ => (pos i _).1.ne']
    simp only [F]
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hN]
  have hc : Clock (prodBasis b) (fun J => ∑ i, F i (J i)) U := fun t J => by
    rw [heat_turns hU hβ hZ (prodBasis b) off J t, hw]
  exact ⟨b, F, fun i => (exists_clock (b i) (F i)).choose, fun i => (exists_clock (b i) (F i)).choose_spec,
    fun t => clock_ext hc (clock_beside fun i => (exists_clock (b i) (F i)).choose_spec) t⟩

end RH.TwoWorlds
