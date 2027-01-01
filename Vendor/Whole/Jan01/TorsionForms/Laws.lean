import Vendor.Whole.Jan01.TorsionForms.Turned

/-!
# Every law of the list is there

* `alt F`: a reading that is linear in each row, added up over the orders with their signs. **`alt_form`**: it is a form.
* `pairLaw π`: for a pairing `π`, the volume of the frame's direction and the `m` directions, with the curvature in the place of each pair. `pairLaw_form`, **`pairLaw_turns`** (under every matrix, with its determinant), **`pairLaw_star`**: its table is a positive number times Lovelock's tensor of the order of the number of pairs.
* **`lovelock_there`**: so every sum `∑ α_k · (Lovelock's tensor of order k)`, `k ≤ m/2`, is the table of a law that is a form and turns with the frame. With `lovelock`: the list is exact.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.CascadeBoxes RH.FromSymmetry

variable {m n : ℕ}

section Alt

variable {U W : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup W] [Module ℝ W]

/-- Added up over the orders. -/
def alt (F : Reading m U W) : Reading m U W := fun x y => ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) * F (fun i => x (σ i)) fun i j => y (σ i) (σ j)

theorem pull_update (e : Fin (m + 1) → U) {Ω : Fin (m + 1) → Fin (m + 1) → W} (hΩ : ∀ i j, Ω j i = -Ω i j) (v : Fin m → Fin (m + 1) → ℝ) (i : Fin m) (c : Fin (m + 1) → ℝ) :
    pullX e (Function.update v i c) = Function.update (pullX e v) i (∑ q, c q • e q) ∧ pullY Ω (Function.update v i c) = setY (pullY Ω v) i fun k => ∑ q, c q • ∑ r, v k r • Ω q r := by
  constructor
  · funext j; by_cases h : j = i
    · subst h; simp [pullX]
    · simp [pullX, h]
  · funext j k; unfold setY
    by_cases h1 : j = i
    · subst h1; rw [if_pos rfl]
      by_cases h2 : k = j
      · subst h2; rw [if_pos rfl]; simp only [pullY, Function.update_self, twice_zero hΩ]
      · rw [if_neg h2]; simp only [pullY, Function.update_self, Function.update_of_ne h2, mul_smul, smul_sum]
    · rw [if_neg h1]
      by_cases h2 : k = i
      · subst h2; rw [if_pos rfl]; simp only [pullY, Function.update_self, Function.update_of_ne h1, smul_sum]
        rw [sum_comm, ← sum_neg_distrib]; refine sum_congr rfl fun q _ => ?_
        rw [← sum_neg_distrib]; exact sum_congr rfl fun r _ => by rw [hΩ q r, smul_neg, smul_smul, mul_comm]
      · rw [if_neg h2]; simp only [pullY, Function.update_of_ne h1, Function.update_of_ne h2]

theorem pullY_skew {Ω : Fin (m + 1) → Fin (m + 1) → W} (hΩ : ∀ i j, Ω j i = -Ω i j) (v : Fin m → Fin (m + 1) → ℝ) : Skew (pullY Ω v) := fun i j => by
  simp only [pullY]; rw [sum_comm, ← sum_neg_distrib]; refine sum_congr rfl fun q _ => ?_
  rw [← sum_neg_distrib]; exact sum_congr rfl fun r _ => by rw [hΩ q r, smul_neg, mul_comm]

/-- **Added up over the orders, a reading linear in each row is a form.** -/
theorem alt_form {F : Reading m U W} (hF : RowLin F) : Form (alt F) := fun e Ω hΩ => by
  let B : MultilinearMap ℝ (fun _ : Fin m => Fin (m + 1) → ℝ) ℝ := MultilinearMap.mk' (fun v => F (pullX e v) (pullY Ω v))
    (fun v i p q => by
      have := hF (pullX e v) (pullY Ω v) (pullY_skew hΩ v) i (∑ r, p r • e r) (∑ r, q r • e r) (fun k => ∑ a, p a • ∑ r, v k r • Ω a r) (fun k => ∑ a, q a • ∑ r, v k r • Ω a r) 1 1
      simp only [(pull_update e hΩ v i _).1, (pull_update e hΩ v i _).2]
      rw [one_mul, one_mul] at this; rw [← this]; congr 2
      · simp [add_smul, sum_add_distrib]
      · funext k; simp [add_smul, sum_add_distrib])
    fun v i t p => by
      have := hF (pullX e v) (pullY Ω v) (pullY_skew hΩ v) i (∑ r, p r • e r) 0 (fun k => ∑ a, p a • ∑ r, v k r • Ω a r) 0 t 0
      simp only [(pull_update e hΩ v i _).1, (pull_update e hΩ v i _).2]
      rw [zero_mul, add_zero] at this; rw [smul_eq_mul, ← this]; congr 2
      · simp [mul_smul, smul_sum]
      · funext k; simp [mul_smul, smul_sum]
  refine ⟨MultilinearMap.alternatization B, fun v => ?_⟩
  rw [MultilinearMap.alternatization_apply]
  refine sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]; rfl

end Alt

theorem sum_form {V κ : Type*} [AddCommGroup V] [Module ℝ V] (A : κ → V [⋀^Fin m]→ₗ[ℝ] ℝ) (s : Finset κ) (v : Fin m → V) : (∑ k ∈ s, A k) v = ∑ k ∈ s, A k v := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert q s hq ih => rw [sum_insert hq, sum_insert hq, AlternatingMap.add_apply, ih]

/-- The components are linear in each row. -/
theorem wt_row {π : Fin m → Fin m} (hπ : ∀ l, π (π l) = l) (s : Fin m → Fin n) : RowLin fun (x : Fin m → Fin n → ℝ) (y : Fin m → Fin m → Mat n) => wt π x y s := fun x y _ i p q u w a b => by
  -- the one place where the row of `i` is read
  let l0 := if i ≤ π i then i else π i
  have key : ∃ K : ℝ, ∀ (p : Fin n → ℝ) (u : Fin m → Mat n), wt π (Function.update x i p) (setY y i u) s = K * (if π i = i then p (s i) else if i < π i then u (π i) (s i) (s (π i)) else -u (π i) (s (π i)) (s i)) := by
    refine ⟨∏ l ∈ univ.erase l0, if π l = l then x l (s l) else if l < π l then y l (π l) (s l) (s (π l)) else 1, fun p u => ?_⟩
    rw [wt, ← mul_prod_erase univ _ (mem_univ l0), mul_comm]
    have inj : ∀ {a b}, π a = π b → a = b := fun {a b} h => by rw [← hπ a, h, hπ]
    congr 1
    · refine prod_congr rfl fun l hl => ?_
      have hl := (mem_erase.1 hl).1
      by_cases h1 : π l = l
      · have : l ≠ i := fun e => hl (by subst e; simp [l0, h1])
        rw [if_pos h1, if_pos h1, Function.update_of_ne this]
      · rw [if_neg h1, if_neg h1]
        by_cases h2 : l < π l
        · rw [if_pos h2, if_pos h2]
          have a1 : l ≠ i := fun e => hl (by subst e; simp [l0, h2.le])
          have a2 : π l ≠ i := fun e => hl (by
            have : ¬i ≤ π i := by rw [← e, hπ]; exact not_le.2 h2
            simp only [l0, if_neg this]; rw [← e, hπ])
          simp [setY, a1, a2]
        · rw [if_neg h2, if_neg h2]
    · by_cases h1 : π i = i
      · have : l0 = i := by simp [l0, h1]
        rw [this, if_pos h1, if_pos h1, Function.update_self]
      · by_cases h2 : i < π i
        · have : l0 = i := by simp [l0, h2.le]
          rw [this, if_neg h1, if_neg h1, if_pos h2, if_pos h2]; simp [setY, h1]
        · have h3 : ¬i ≤ π i := fun h => h2 (lt_of_le_of_ne h (Ne.symm h1))
          have : l0 = π i := by simp [l0, h3]
          rw [this, hπ, if_neg (Ne.symm h1), if_pos (not_le.1 h3), if_neg h1, if_neg h2]; simp [setY, h1]
  obtain ⟨K, hK⟩ := key
  show wt _ _ _ _ = a * wt _ _ _ _ + b * wt _ _ _ _
  rw [hK, hK, hK]
  split_ifs <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.smul_apply] <;> ring

/-- The volume with a curvature on each pair, in one order. -/
def volRead (π : Fin m → Fin m) (a : Fin (m + 1)) : Reading m (Fin (m + 1) → ℝ) (Mat (m + 1)) := fun x y => ∑ s, volN a s * wt π x y s

theorem volRead_row {π : Fin m → Fin m} (hπ : ∀ l, π (π l) = l) (a : Fin (m + 1)) : RowLin (volRead π a) := fun x y hy i p q u w s t => by
  simp only [volRead]
  have := fun q' => wt_row hπ q' x y hy i p q u w s t
  simp only at this
  simp only [this, mul_add, sum_add_distrib, mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by ring

/-- **The law of a pairing.** -/
def pairLaw (π : Fin m → Fin m) : FluxN m := fun a => alt (volRead π a)

theorem pairLaw_form {π : Fin m → Fin m} (hπ : ∀ l, π (π l) = l) : IsFormN (pairLaw π) := fun a e Ω h1 _ => alt_form (volRead_row hπ a) e Ω h1

/-- The volume of turned axes. -/
theorem volN_turn (M : Mat (m + 1)) (a : Fin (m + 1)) (q : Fin m → Fin (m + 1)) : ∑ b, ∑ s : Fin m → Fin (m + 1), M b a * (∏ l, M (s l) (q l)) * volN b s = M.det * volN a q := by
  have h := (Matrix.detRowAlternating (n := Fin (m + 1)) (R := ℝ)).toMultilinearMap.map_sum (fun i (p : Fin (m + 1)) => M p ((Matrix.vecCons a q : Fin (m + 1) → Fin (m + 1)) i) • (ax p : Fin (m + 1) → ℝ))
  have l : (Matrix.detRowAlternating (n := Fin (m + 1)) (R := ℝ)).toMultilinearMap (fun i => ∑ p, M p ((Matrix.vecCons a q : Fin (m + 1) → Fin (m + 1)) i) • (ax p : Fin (m + 1) → ℝ)) = M.det * volN a q := by
    show Matrix.det (Matrix.of fun i => ∑ p, M p ((Matrix.vecCons a q : Fin (m + 1) → Fin (m + 1)) i) • (ax p : Fin (m + 1) → ℝ)) = _
    rw [volN, mul_comm, ← det_transpose M, ← det_mul]
    congr 1; ext i j
    rw [Matrix.mul_apply]
    refine Fin.cases ?_ (fun i => ?_) i
    · show (∑ p, M p a • (ax p : Fin (m + 1) → ℝ)) j = ∑ k, ax a k * M j k; simp [ax]
    · show (∑ p, M p (q i) • (ax p : Fin (m + 1) → ℝ)) j = ∑ k, ax (q i) k * M j k; simp [ax]
  rw [← l, h, ← (Fin.consEquiv fun _ => Fin (m + 1)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => sum_congr rfl fun s _ => ?_
  refine Eq.trans ?_ ((Matrix.detRowAlternating (n := Fin (m + 1)) (R := ℝ)).toMultilinearMap.map_smul_univ (fun i => M ((Fin.cons b s : Fin (m + 1) → Fin (m + 1)) i) ((Matrix.vecCons a q : Fin (m + 1) → Fin (m + 1)) i)) fun i => (ax ((Fin.cons b s : Fin (m + 1) → Fin (m + 1)) i) : Fin (m + 1) → ℝ)).symm
  rw [Fin.prod_univ_succ, smul_eq_mul]
  have : volN b s = (Matrix.detRowAlternating (n := Fin (m + 1)) (R := ℝ)).toMultilinearMap fun i => (ax ((Fin.cons b s : Fin (m + 1) → Fin (m + 1)) i) : Fin (m + 1) → ℝ) := by
    show Matrix.det _ = Matrix.det _
    congr 1; funext i; refine Fin.cases rfl (fun i => rfl) i
  rw [this]; rfl

/-- The components of turned data. -/
theorem wt_turn {π : Fin m → Fin m} (hπ : ∀ l, π (π l) = l) (M : Mat n) (x : Fin m → Fin n → ℝ) (y : Fin m → Fin m → Mat n) (s : Fin m → Fin n) :
    wt π (fun i => M *ᵥ x i) (fun i j => M * y i j * Mᵀ) s = ∑ q : Fin m → Fin n, (∏ l, M (s l) (q l)) * wt π x y q := by
  obtain ⟨j, θ, h1, h2⟩ := pairing_normal hπ
  rw [wt_normal θ h1 h2 hπ, ← (split3 θ).sum_comp]
  have e : ∀ z : (Fin j → Fin n) × (Fin (firsts π).card → Fin n) × (Fin (firsts π).card → Fin n), (∏ l, M (s l) (split3 θ z l)) * wt π x y (split3 θ z) =
      (∏ i, M (s (θ (Sum.inl i))) (z.1 i) * x (θ (Sum.inl i)) (z.1 i)) * ∏ i, M (s (θ (Sum.inr (Sum.inl i)))) (z.2.1 i) * y (θ (Sum.inr (Sum.inl i))) (θ (Sum.inr (Sum.inr i))) (z.2.1 i) (z.2.2 i) * M (s (θ (Sum.inr (Sum.inr i)))) (z.2.2 i) := fun z => by
    rw [wt_normal θ h1 h2 hπ, ← θ.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [split3_apply, Sum.elim_inl, Sum.elim_inr, prod_mul_distrib]; ring
  simp only [e, Fintype.sum_prod_type]
  have p1 : ∏ i, (M *ᵥ x (θ (Sum.inl i))) (s (θ (Sum.inl i))) = ∑ h : Fin j → Fin n, ∏ i, M (s (θ (Sum.inl i))) (h i) * x (θ (Sum.inl i)) (h i) := by
    simp only [mulVec, dotProduct]; rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  have p2 : ∏ i, (M * y (θ (Sum.inr (Sum.inl i))) (θ (Sum.inr (Sum.inr i))) * Mᵀ) (s (θ (Sum.inr (Sum.inl i)))) (s (θ (Sum.inr (Sum.inr i)))) =
      ∑ c : Fin (firsts π).card → Fin n, ∑ c' : Fin (firsts π).card → Fin n, ∏ i, M (s (θ (Sum.inr (Sum.inl i)))) (c i) * y (θ (Sum.inr (Sum.inl i))) (θ (Sum.inr (Sum.inr i))) (c i) (c' i) * M (s (θ (Sum.inr (Sum.inr i)))) (c' i) := by
    have : ∀ i, (M * y (θ (Sum.inr (Sum.inl i))) (θ (Sum.inr (Sum.inr i))) * Mᵀ) (s (θ (Sum.inr (Sum.inl i)))) (s (θ (Sum.inr (Sum.inr i)))) =
        ∑ c, ∑ c', M (s (θ (Sum.inr (Sum.inl i)))) c * y (θ (Sum.inr (Sum.inl i))) (θ (Sum.inr (Sum.inr i))) c c' * M (s (θ (Sum.inr (Sum.inr i)))) c' := fun i => by
      rw [Matrix.mul_apply, sum_comm]; refine sum_congr rfl fun c' _ => ?_
      rw [Matrix.mul_apply, sum_mul]; rfl
    simp only [this]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]; refine sum_congr rfl fun c _ => ?_
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rw [p1, p2, sum_mul]; refine sum_congr rfl fun h _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun c _ => ?_
  rw [mul_sum]

/-- **It turns with the frame**, under every matrix. -/
theorem pairLaw_turns {π : Fin m → Fin m} (hπ : ∀ l, π (π l) = l) (M : Mat (m + 1)) : TurnsD (pairLaw π) M := fun a x y _ _ => by
  have one : ∀ (x : Fin m → Fin (m + 1) → ℝ) (y : Fin m → Fin m → Mat (m + 1)), ∑ b, M b a * volRead π b (fun i => M *ᵥ x i) (fun i j => M * y i j * Mᵀ) = M.det * volRead π a x y := fun x y => by
    simp only [volRead, wt_turn hπ]
    calc _ = ∑ q : Fin m → Fin (m + 1), (∑ b, ∑ s : Fin m → Fin (m + 1), M b a * (∏ l, M (s l) (q l)) * volN b s) * wt π x y q := by
          simp only [mul_sum, sum_mul]
          rw [sum_comm' (t' := univ) (s' := fun _ => univ) (by simp)]
          have : ∀ b, ∑ s : Fin m → Fin (m + 1), ∑ q : Fin m → Fin (m + 1), M b a * (volN b s * ((∏ l, M (s l) (q l)) * wt π x y q)) = ∑ q : Fin m → Fin (m + 1), ∑ s : Fin m → Fin (m + 1), M b a * (∏ l, M (s l) (q l)) * volN b s * wt π x y q := fun b => by
            rw [sum_comm]; exact sum_congr rfl fun q _ => sum_congr rfl fun s _ => by ring
          rw [sum_comm]
          simp only [this]
          rw [sum_comm]
      _ = _ := by simp only [volN_turn, mul_sum]; exact sum_congr rfl fun q _ => by ring
  simp only [pairLaw, alt, mul_sum]
  rw [sum_comm]; refine sum_congr rfl fun σ _ => ?_
  have := one (fun i => x (σ i)) fun i j => y (σ i) (σ j)
  calc _ = ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∑ b, M b a * volRead π b (fun i => M *ᵥ x (σ i)) (fun i j => M * y (σ i) (σ j) * Mᵀ) := by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
    _ = _ := by rw [this]; ring

theorem volN_perm (d : Fin (m + 1)) (r : Fin m → Fin (m + 1)) (σ : Equiv.Perm (Fin m)) : volN d (r ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * volN d r := by
  have := ((Matrix.detRowAlternating (n := Fin (m + 1)) (R := ℝ)).curryLeft (ax d)).map_perm (fun i => (ax (r i) : Fin (m + 1) → ℝ)) σ
  rw [Units.smul_def, zsmul_eq_mul] at this; exact this

theorem volN_swap (d : Fin (m + 1)) (r : Fin m → Fin (m + 1)) {i j : Fin m} (h : i ≠ j) : volN d (r ∘ Equiv.swap i j) = -volN d r := by
  rw [volN_perm, Equiv.Perm.sign_swap h]; simp

theorem volN_ne {d : Fin (m + 1)} {r : Fin m → Fin (m + 1)} (hr : Function.Injective r) (hd : ∀ i, r i ≠ d) : volN d r ≠ 0 := by
  have hp : Function.Injective (Fin.cons d r : Fin (m + 1) → Fin (m + 1)) := Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hd i hi, hr⟩
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hp)
  have e : (Matrix.of (Matrix.vecCons (ax d) fun i => ax (r i)) : Mat (m + 1)) = (1 : Mat (m + 1)).submatrix σ id := by
    ext i j; rw [Matrix.submatrix_apply, Matrix.one_apply]; refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  rw [volN, e, Matrix.det_permute, det_one, mul_one]
  exact_mod_cast Int.cast_ne_zero.2 (Units.ne_zero (Equiv.Perm.sign σ))

/-- The table of a reading added up over the orders. -/
theorem star_alt (F : Fin (m + 1) → Reading m (Fin (m + 1) → ℝ) (Mat (m + 1))) (ε : Fin (m + 1) → ℝ) (R : Cu (m + 1)) (a d : Fin (m + 1)) :
    starN ε (fun a => alt (F a)) R a d = ε d * ((Nat.factorial m : ℝ) * ∑ r : Fin m → Fin (m + 1), volN d r * F a (fun i => ax (r i)) (cuN ε R r)) := by
  show ε d * _ = _
  congr 1
  simp only [alt, mul_sum (s := (univ : Finset (Equiv.Perm (Fin m))))]
  rw [sum_comm]
  have each : ∀ σ : Equiv.Perm (Fin m), ∑ r : Fin m → Fin (m + 1), volN d r * (((Equiv.Perm.sign σ : ℤ) : ℝ) * F a (fun i => ax (r (σ i))) fun i j => cuN ε R r (σ i) (σ j)) =
      ∑ r : Fin m → Fin (m + 1), volN d r * F a (fun i => ax (r i)) (cuN ε R r) := fun σ => by
    rw [← (Equiv.arrowCongr σ (Equiv.refl (Fin (m + 1)))).symm.sum_comp (fun r : Fin m → Fin (m + 1) => volN d r * F a (fun i => ax (r i)) (cuN ε R r))]
    refine sum_congr rfl fun r _ => ?_
    have e : (Equiv.arrowCongr σ (Equiv.refl (Fin (m + 1)))).symm r = r ∘ σ := rfl
    rw [e, volN_perm, mul_comm (((Equiv.Perm.sign σ : ℤ) : ℝ)) (volN d r), mul_assoc]; rfl
  simp only [each, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- **Its table is Lovelock's tensor.** -/
theorem pairLaw_star {π : Fin m → Fin m} (hπ : ∀ l, π (π l) = l) : ∃ c : ℝ, 0 < c ∧ ∀ (ε : Fin (m + 1) → ℝ) (R : Cu (m + 1)) a d, starN ε (pairLaw π) R a d = ε d * (c * (lovR (m + 1) (firsts π).card).val (rup ε R) d a) := by
  obtain ⟨c, hc, h⟩ := pair_volumes hπ
  refine ⟨(Nat.factorial m : ℝ) * c, mul_pos (Nat.cast_pos.2 (Nat.factorial_pos m)) hc, fun ε R a d => ?_⟩
  rw [show starN ε (pairLaw π) R a d = starN ε (fun a => alt (volRead π a)) R a d from rfl, star_alt, mul_assoc, show (rup ε R) = fun x x' b b' => upN ε R x x' b b' from rfl, ← h]
  congr 2; refine sum_congr rfl fun r _ => ?_
  simp only [volRead, mul_sum]
  exact sum_congr rfl fun s _ => by rw [mul_assoc]; rfl

/-- `k` pairs side by side. -/
def sidePairs (k : ℕ) (h : 2 * k ≤ m) (l : Fin m) : Fin m := ⟨if l.1 < 2 * k then (if l.1 % 2 = 0 then l.1 + 1 else l.1 - 1) else l.1, by have := l.2; split_ifs <;> omega⟩

theorem sidePairs_inv {k : ℕ} (h : 2 * k ≤ m) (l : Fin m) : sidePairs k h (sidePairs k h l) = l := by
  refine Fin.ext ?_; simp only [sidePairs]; split_ifs <;> omega

theorem sidePairs_card {k : ℕ} (h : 2 * k ≤ m) : (firsts (sidePairs k h)).card = k := by
  have : firsts (sidePairs k h) = (univ : Finset (Fin k)).image fun i => (⟨2 * i.1, by have := i.2; omega⟩ : Fin m) := by
    ext l; simp only [firsts, mem_filter, mem_univ, true_and, mem_image, Fin.lt_def, sidePairs, Fin.ext_iff]
    constructor
    · intro h'; refine ⟨⟨l.1 / 2, ?_⟩, ?_⟩ <;> split_ifs at h' <;> (try simp only []) <;> omega
    · rintro ⟨i, hi⟩; have := i.2; split_ifs <;> omega
  rw [this, card_image_of_injective _ fun a b e => Fin.ext (by have := congrArg Fin.val e; simp only at this; omega), card_univ, Fintype.card_fin]

/-- **Every law of Lovelock's list is there**: for any numbers `α_k` there is a law that is a form, turns with the frame under every matrix, and has the table `∑ α_k · (Lovelock's tensor of order k)`. -/
theorem lovelock_there (m : ℕ) (α : ℕ → ℝ) : ∃ Φ : FluxN m, IsFormN Φ ∧ (∀ M, TurnsD Φ M) ∧ ∀ (ε : Fin (m + 1) → ℝ) (R : Cu (m + 1)) a d, starN ε Φ R a d = ε d * ∑ k ∈ range (m / 2 + 1), α k * (lovR (m + 1) k).val (rup ε R) d a := by
  have one : ∀ k ∈ range (m / 2 + 1), ∃ Φ : FluxN m, IsFormN Φ ∧ (∀ M, TurnsD Φ M) ∧ ∀ (ε : Fin (m + 1) → ℝ) (R : Cu (m + 1)) a d, starN ε Φ R a d = ε d * (lovR (m + 1) k).val (rup ε R) d a := fun k hk => by
    have h : 2 * k ≤ m := by have := mem_range.1 hk; omega
    have inv := sidePairs_inv h
    obtain ⟨c, hc, hs⟩ := pairLaw_star inv
    refine ⟨fun a x y => c⁻¹ * pairLaw (sidePairs k h) a x y, fun a e Ω h1 h2 => ?_, fun M a x y h1 h2 => ?_, fun ε R a d => ?_⟩
    · obtain ⟨A, hA⟩ := pairLaw_form inv a e Ω h1 h2
      exact ⟨c⁻¹ • A, fun v => by show c⁻¹ * pairLaw _ _ _ _ = _; rw [hA]; rfl⟩
    · have := pairLaw_turns inv M a x y h1 h2
      calc _ = c⁻¹ * ∑ b, M b a * pairLaw (sidePairs k h) b (fun i => M *ᵥ x i) (fun i j => M * y i j * Mᵀ) := by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
        _ = _ := by rw [this]; ring
    · have := hs ε R a d
      rw [sidePairs_card h] at this
      calc _ = c⁻¹ * starN ε (pairLaw (sidePairs k h)) R a d := by
            show ε d * _ = c⁻¹ * (ε d * _); rw [mul_left_comm, mul_sum (a := c⁻¹)]; congr 1; exact sum_congr rfl fun r _ => by ring
        _ = _ := by rw [this]; field_simp
  choose! Φ h1 h2 h3 using one
  refine ⟨fun a x y => ∑ k ∈ range (m / 2 + 1), α k * Φ k a x y, fun a e Ω w1 w2 => ?_, fun M a x y w1 w2 => ?_, fun ε R a d => ?_⟩
  · choose! A hA using fun k hk => h1 k hk a e Ω w1 w2
    refine ⟨∑ k ∈ range (m / 2 + 1), α k • A k, fun v => ?_⟩
    rw [sum_form]
    exact sum_congr rfl fun k hk => by rw [hA k hk]; rfl
  · simp only [mul_sum]
    rw [sum_comm]; refine sum_congr rfl fun k hk => ?_
    have := h2 k hk M a x y w1 w2
    calc _ = α k * ∑ b, M b a * Φ k b (fun i => M *ᵥ x i) (fun i j => M * y i j * Mᵀ) := by rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
      _ = _ := by rw [this]; ring
  · have e : ∑ k ∈ range (m / 2 + 1), α k * starN ε (Φ k) R a d = ε d * ∑ k ∈ range (m / 2 + 1), α k * (lovR (m + 1) k).val (rup ε R) d a := by
      rw [mul_sum]; exact sum_congr rfl fun k hk => by rw [h3 k hk]; ring
    rw [← e]
    show ε d * _ = ∑ k ∈ _, α k * (ε d * _)
    simp only [mul_sum]
    rw [sum_comm]; exact sum_congr rfl fun k _ => sum_congr rfl fun r _ => by ring

end RH.TorsionForms
