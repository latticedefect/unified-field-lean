import Mathlib

/-!
# The values of a symmetric map, in order, move no faster than the map

Tom, 2026-12-26: "larger spins, where neighbouring bands can touch".

* **`weyl`**: on a finite-dimensional space, if two symmetric maps differ by at most `η`, their values taken in decreasing order differ by at most `η`, place by place (H. Weyl, 1912). Mathlib has the ordered list
  (`LinearMap.IsSymmetric.eigenvalues`) and not this inequality.
* `sorted_eq`: a decreasing list of `n` numbers that contains all numbers of a strictly decreasing list of `n` numbers is that list.
-/

set_option autoImplicit false

noncomputable section

namespace RH.DiracTwistor

open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {A A' : V →ₗ[ℂ] V} {n : ℕ}

theorem quad_eq (hA : A.IsSymmetric) (hn : Module.finrank ℂ V = n) (x : V) : (⟪x, A x⟫_ℂ).re = ∑ i, hA.eigenvalues hn i * ‖⟪hA.eigenvectorBasis hn i, x⟫_ℂ‖ ^ 2 := by
  set e := hA.eigenvectorBasis hn with he
  rw [← e.sum_inner_mul_inner x (A x), Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hA (e i) x, show A (e i) = _ from hA.apply_eigenvectorBasis hn i, inner_smul_left, ← inner_conj_symm x (e i)]
  have h : (starRingEnd ℂ) ⟪e i, x⟫_ℂ * ((starRingEnd ℂ) ((hA.eigenvalues hn i : ℝ) : ℂ) * ⟪e i, x⟫_ℂ) = ((hA.eigenvalues hn i * ‖⟪e i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_ofReal, ← mul_assoc, mul_comm ((starRingEnd ℂ) _), mul_assoc, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  exact (congrArg Complex.re h).trans (Complex.ofReal_re _)

theorem weyl_le (hA : A.IsSymmetric) (hA' : A'.IsSymmetric) (hn : Module.finrank ℂ V = n) {η : ℝ} (hη : ∀ x, ‖A x - A' x‖ ≤ η * ‖x‖) (i : Fin n) : hA.eigenvalues hn i ≤ hA'.eigenvalues hn i + η := by
  set e := hA.eigenvectorBasis hn
  set e' := hA'.eigenvectorBasis hn
  -- a vector with no part along the later directions of `A` or the earlier directions of `A'`
  let L : V →ₗ[ℂ] ({j : Fin n // j ≠ i} → ℂ) := LinearMap.pi fun j => if i < j.1 then (innerSL ℂ (e j.1)).toLinearMap else (innerSL ℂ (e' j.1)).toLinearMap
  have hlt : Module.finrank ℂ ({j : Fin n // j ≠ i} → ℂ) < Module.finrank ℂ V := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq, hn]
    have := i.pos
    omega
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  have hLx : ∀ j : {j : Fin n // j ≠ i}, L x j = 0 := fun j => congrFun (LinearMap.mem_ker.1 hx) j
  have h1 : ∀ j, i < j → ⟪e j, x⟫_ℂ = 0 := fun j hj => by
    have := hLx ⟨j, hj.ne'⟩
    simpa [L, hj] using this
  have h2 : ∀ j, j < i → ⟪e' j, x⟫_ℂ = 0 := fun j hj => by
    have := hLx ⟨j, hj.ne⟩
    simpa [L, not_lt.2 hj.le] using this
  have q1 : hA.eigenvalues hn i * ‖x‖ ^ 2 ≤ (⟪x, A x⟫_ℂ).re := by
    rw [quad_eq hA hn, ← e.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases lt_or_ge i j with hj | hj
    · rw [show ⟪hA.eigenvectorBasis hn j, x⟫_ℂ = 0 from h1 j hj]; simp
    · exact mul_le_mul_of_nonneg_right (hA.eigenvalues_antitone hn hj) (sq_nonneg _)
  have q2 : (⟪x, A' x⟫_ℂ).re ≤ hA'.eigenvalues hn i * ‖x‖ ^ 2 := by
    rw [quad_eq hA' hn, ← e'.sum_sq_norm_inner_right x, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rcases lt_or_ge j i with hj | hj
    · rw [show ⟪hA'.eigenvectorBasis hn j, x⟫_ℂ = 0 from h2 j hj]; simp
    · exact mul_le_mul_of_nonneg_right (hA'.eigenvalues_antitone hn hj) (sq_nonneg _)
  have q3 : (⟪x, A x⟫_ℂ).re - (⟪x, A' x⟫_ℂ).re ≤ η * ‖x‖ ^ 2 := by
    rw [← Complex.sub_re, ← inner_sub_right]
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    have := mul_le_mul_of_nonneg_left (hη x) (norm_nonneg x)
    linarith [this]
  have hpos : 0 < ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx0; positivity
  exact le_of_mul_le_mul_right (by linarith) hpos

/-- **Weyl's inequality**: the ordered values move no faster than the map. -/
theorem weyl (hA : A.IsSymmetric) (hA' : A'.IsSymmetric) (hn : Module.finrank ℂ V = n) {η : ℝ} (hη : ∀ x, ‖A x - A' x‖ ≤ η * ‖x‖) (i : Fin n) : |hA.eigenvalues hn i - hA'.eigenvalues hn i| ≤ η := by
  have h1 := weyl_le hA hA' hn hη i
  have h2 := weyl_le hA' hA hn (fun x => by rw [norm_sub_rev]; exact hη x) i
  rw [abs_le]
  constructor <;> linarith

/-- A decreasing list that contains a strictly decreasing list of the same length is that list. -/
theorem sorted_eq {f g : Fin n → ℝ} (hf : Antitone f) (hg : StrictAnti g) (h : ∀ i, ∃ j, f j = g i) : f = g := by
  classical
  have hsub : Finset.univ.image g ⊆ Finset.univ.image f := fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨j, hj⟩ := h i
    exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, hj⟩
  have cg : (Finset.univ.image g).card = n := by rw [Finset.card_image_of_injective _ hg.injective, Finset.card_univ, Fintype.card_fin]
  have cf : (Finset.univ.image f).card ≤ n := Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  have heq : Finset.univ.image g = Finset.univ.image f := Finset.eq_of_subset_of_card_le hsub (by rw [cg]; exact cf)
  have hinj : Function.Injective f := by
    have : (Finset.univ.image f).card = (Finset.univ : Finset (Fin n)).card := by rw [← heq, cg, Finset.card_univ, Fintype.card_fin]
    exact fun a b hab => Finset.card_image_iff.1 this (Finset.mem_coe.2 (Finset.mem_univ a)) (Finset.mem_coe.2 (Finset.mem_univ b)) hab
  have hfs : StrictAnti f := hf.strictAnti_of_injective hinj
  have hr : Set.range f = Set.range g := by
    have := congrArg (fun s : Finset ℝ => (s : Set ℝ)) heq
    simpa using this.symm
  have : (fun i => -f i) = fun i => -g i := (StrictMono.range_inj (f := fun i => -f i) (g := fun i => -g i) (fun a b hab => neg_lt_neg (hfs hab)) fun a b hab => neg_lt_neg (hg hab)).1 (by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := (hr ▸ Set.mem_range_self i : f i ∈ Set.range g)
      exact ⟨j, by show -g j = -f i; rw [hj]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := (hr.symm ▸ Set.mem_range_self i : g i ∈ Set.range f)
      exact ⟨j, by show -f j = -g i; rw [hj]⟩)
  funext i
  exact neg_injective (congrFun this i)

end RH.DiracTwistor
