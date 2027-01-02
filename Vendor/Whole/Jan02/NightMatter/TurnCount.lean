import Vendor.Whole.Jan02.NightMatter.ColourActs

/-!
# How many turns a hole has: one for each spin if they differ, the square of their number if they are equal

**Tom's text** (thesis, chapter 8, §8.1.4b, "The ninth gluon IS the photon"; list items 15 and 102): the group of the cell is `U(3)` and not `SU(3)`; the ninth is the singlet, which leaves the strong sector along the axis. The port had the numbers: the spin ladder `(d − 2)/2 = 3, 7, 11` (`RH.ThesisCh8.Sept.spin_ladder`),
`3² − 1 = 8`, `8 + 3 + 1 = 12`. Here the numbers get their object, the hole.

`turns a` is the space of the skew matrices that commute with the matrix of the spins `a` and leave time alone. By `RH.NightMatter.ColourActs.turns_of_the_hole` each of them is a Killing field of the Myers–Perry metric, and different ones are different fields.

* **`different_spins`**: if no spin is zero and no two have the same size, `turns a` has dimension `n`, the number of the spins: each plane turns in itself. In 8, 16, 24 dimensions these are `3, 7, 11`.
* **`equal_spins`**: if all spins are equal and not zero it has dimension `n²`: in 8, 16, 24 dimensions `9, 49, 121`.
* **`eight_and_one`**: for three equal spins the nine are the octonions' eight (the derivations of `𝕆` that kill `e₇`) and the hole's own rotation, and the two have only zero in common. **`ninth_not_octonion`**: the ninth, multiplication by `e₇` on the three planes, is no derivation of the octonions. It commutes with
  the eight, as every turn commutes with the spins.

**What it teaches.** The step from `3` to `9 = 8 + 1` is not a choice of a group: it is what equal spins leave free. The ninth is the spin of the hole itself.

**What it is not.** That the eight are gluons and the ninth the photon: a reading, as in the thesis. That a hole has no other Killing fields than these and the one along time is not proved.

**Triviality check.** What commutes with a complex structure is a complex matrix; the skew ones are `u(n)`, of dimension `n²`. New is that it is the hole's.
-/

set_option autoImplicit false

noncomputable section

namespace RH.NightMatter.TurnCount

open Matrix RH.GravityLaw.MyersPerryVacuum RH.NightMatter.ColourActs

variable {n : ℕ}

/-- **The turns of a hole with the spins `a`.** -/
def turns (a : Fin n → ℝ) : Submodule ℝ (Matrix (Fin (2 + (n + n))) (Fin (2 + (n + n))) ℝ) where
  carrier := {A | (∀ i j, A i j + A j i = 0) ∧ A * spinJ a = spinJ a * A ∧ ∀ i, A i (iT n) = 0}
  add_mem' := by
    rintro A B ⟨a1, a2, a3⟩ ⟨b1, b2, b3⟩
    refine ⟨fun i j => ?_, by rw [Matrix.add_mul, Matrix.mul_add, a2, b2], fun i => by rw [Matrix.add_apply, a3, b3, add_zero]⟩
    rw [Matrix.add_apply, Matrix.add_apply]; linarith [a1 i j, b1 i j]
  zero_mem' := ⟨fun _ _ => by simp, by simp, fun _ => rfl⟩
  smul_mem' := by
    rintro c A ⟨a1, a2, a3⟩
    refine ⟨fun i j => ?_, by rw [Matrix.smul_mul, Matrix.mul_smul, a2], fun i => by rw [Matrix.smul_apply, a3, smul_zero]⟩
    rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_add, a1, mul_zero]

/-! ## Entries -/

section entries
variable (a : Fin n → ℝ) (A : Matrix (Fin (2 + (n + n))) (Fin (2 + (n + n))) ℝ)

theorem mul_spin (i : Fin (2 + (n + n))) : (A * spinJ a) i (iT n) = 0 ∧ (A * spinJ a) i (iR n) = 0 ∧ (∀ l, (A * spinJ a) i (iY l) = A i (iF l) * a l) ∧ ∀ l, (A * spinJ a) i (iF l) = -(A i (iY l) * a l) := by
  obtain ⟨t1, t2, t3, t4, t3', t4', t5, t6⟩ := spinJ_entries a
  refine ⟨?_, ?_, fun l => ?_, fun l => ?_⟩ <;> rw [Matrix.mul_apply, sumD] <;>
    simp [t1, t2, t3, t4, t3', t4', (t5 _ _).1, (t5 _ _).2, (t6 _ _).1, (t6 _ _).2]

theorem spin_mul (k : Fin (2 + (n + n))) : (spinJ a * A) (iT n) k = 0 ∧ (spinJ a * A) (iR n) k = 0 ∧ (∀ j, (spinJ a * A) (iY j) k = -(a j * A (iF j) k)) ∧ ∀ j, (spinJ a * A) (iF j) k = a j * A (iY j) k := by
  obtain ⟨t1, t2, t3, t4, t3', t4', t5, t6⟩ := spinJ_entries a
  refine ⟨?_, ?_, fun j => ?_, fun j => ?_⟩ <;> rw [Matrix.mul_apply, sumD] <;>
    simp [t1, t2, t3, t4, t3', t4', (t5 _ _).1, (t5 _ _).2, (t6 _ _).1, (t6 _ _).2]

end entries

/-- **What a turn looks like** when no spin is zero: nothing on time and on the axis, and between the planes two relations. -/
theorem turn_shape {a : Fin n → ℝ} (ha : ∀ j, a j ≠ 0) {A : Matrix (Fin (2 + (n + n))) (Fin (2 + (n + n))) ℝ} (hA : A ∈ turns a) :
    (∀ k, A (iT n) k = 0) ∧ (∀ k, A (iR n) k = 0) ∧ (∀ k, A k (iR n) = 0) ∧ (∀ j l, A (iY j) (iF l) * a l = -(a j * A (iF j) (iY l))) ∧ ∀ j l, A (iY j) (iY l) * a l = a j * A (iF j) (iF l) := by
  obtain ⟨hs, hc, ht⟩ := hA
  have e : ∀ i k, (A * spinJ a) i k = (spinJ a * A) i k := fun i k => by rw [hc]
  have r : ∀ k, A (iR n) k = 0 := fun k => by
    induction k using casesD with
    | hT => exact ht _
    | hR => linarith [hs (iR n) (iR n)]
    | hY l =>
      have h := e (iR n) (iF l)
      rw [(mul_spin a A _).2.2.2, (spin_mul a A _).2.1] at h
      exact (mul_eq_zero.1 (neg_eq_zero.1 h)).resolve_right (ha l)
    | hF l =>
      have h := e (iR n) (iY l)
      rw [(mul_spin a A _).2.2.1, (spin_mul a A _).2.1] at h
      exact (mul_eq_zero.1 h).resolve_right (ha l)
  refine ⟨fun k => by linarith [hs (iT n) k, ht k], r, fun k => by linarith [hs (iR n) k, r k], fun j l => ?_, fun j l => ?_⟩
  · have h := e (iY j) (iY l)
    rwa [(mul_spin a A _).2.2.1, (spin_mul a A _).2.2.1] at h
  · have h := e (iY j) (iF l)
    rw [(mul_spin a A _).2.2.2, (spin_mul a A _).2.2.1] at h
    linarith

/-! ## Different spins -/

/-- Any set of rates in the planes commutes with the spins. -/
theorem spin_in_turns (a b : Fin n → ℝ) : spinJ b ∈ turns a := by
  refine ⟨(common_turn b).1, ?_, (common_turn b).2.2⟩
  rw [spinJ, spinJ, blk_mul, blk_mul]
  congr 1 <;> first | (funext j; simp; ring) | simp

/-- **Spins of different size leave one turn for each plane.** -/
theorem different_spins {a : Fin n → ℝ} (ha : ∀ j, a j ≠ 0) (hd : ∀ j l, j ≠ l → a j ^ 2 ≠ a l ^ 2) : Module.finrank ℝ (turns a) = n := by
  let f : turns a →ₗ[ℝ] (Fin n → ℝ) := { toFun := fun A j => A.1 (iY j) (iF j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨A, hA⟩ h
    have hf : ∀ j, A (iY j) (iF j) = 0 := fun j => congrFun h j
    obtain ⟨rT, rR, cR, e1, e2⟩ := turn_shape ha hA
    obtain ⟨hs, hc, ht⟩ := hA
    apply Subtype.ext
    show A = 0
    ext i k
    induction i using casesD with
    | hT => exact rT k
    | hR => exact rR k
    | hY j =>
      induction k using casesD with
      | hT => exact ht _
      | hR => exact cR _
      | hY l =>
        by_cases h : j = l
        · subst h; show A _ _ = 0; linarith [hs (iY j) (iY j)]
        · exact (planes_apart hc (hd j l h)).1
      | hF l =>
        by_cases h : j = l
        · subst h; exact hf j
        · exact (planes_apart hc (hd j l h)).2.1
    | hF j =>
      induction k using casesD with
      | hT => exact ht _
      | hR => exact cR _
      | hY l =>
        by_cases h : j = l
        · subst h; show A _ _ = 0; linarith [hs (iF j) (iY j), hf j]
        · exact (planes_apart hc (hd j l h)).2.2.1
      | hF l =>
        by_cases h : j = l
        · subst h; show A _ _ = 0; linarith [hs (iF j) (iF j)]
        · exact (planes_apart hc (hd j l h)).2.2.2
  have sur : Function.Surjective f := fun c => by
    refine ⟨⟨spinJ fun j => -c j, spin_in_turns a _⟩, funext fun j => ?_⟩
    show spinJ (fun j => -c j) (iY j) (iF j) = c j
    rw [((spinJ_entries fun j => -c j).2.2.2.2.2.2.1 j j).2, if_pos rfl, neg_neg]
  rw [(LinearEquiv.ofBijective f ⟨inj, sur⟩).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-! ## Equal spins -/

/-- The turn made from any square matrix: its skew part turns the planes into each other, its symmetric part turns with the spins. -/
def made (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin (2 + (n + n))) (Fin (2 + (n + n))) ℝ :=
  (fromBlocks 0 0 0 (fromBlocks (Matrix.of fun j l => (M j l - M l j) / 2) (Matrix.of fun j l => (M j l + M l j) / 2) (Matrix.of fun j l => -((M j l + M l j) / 2)) (Matrix.of fun j l => (M j l - M l j) / 2))).submatrix (eD n) (eD n)

theorem made_entries (M : Matrix (Fin n) (Fin n) ℝ) : (∀ k, made M (iT n) k = 0) ∧ (∀ k, made M (iR n) k = 0) ∧ (∀ k, made M k (iT n) = 0) ∧ (∀ k, made M k (iR n) = 0) ∧
    (∀ j l, made M (iY j) (iY l) = (M j l - M l j) / 2) ∧ (∀ j l, made M (iY j) (iF l) = (M j l + M l j) / 2) ∧
    (∀ j l, made M (iF j) (iY l) = -((M j l + M l j) / 2)) ∧ ∀ j l, made M (iF j) (iF l) = (M j l - M l j) / 2 := by
  refine ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_, fun j l => ?_, fun j l => ?_, fun j l => ?_, fun j l => ?_⟩
  iterate 4 (induction k using casesD <;> simp [made])
  all_goals simp [made]

theorem made_mem (s : ℝ) (M : Matrix (Fin n) (Fin n) ℝ) : made M ∈ turns fun _ : Fin n => s := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := made_entries M
  refine ⟨fun i j => ?_, ?_, m3⟩
  · induction i using casesD <;> induction j using casesD <;> simp only [m1, m2, m3, m4, m5, m6, m7, m8] <;> ring
  · ext i k
    obtain ⟨p1, p2, p3, p4⟩ := mul_spin (fun _ : Fin n => s) (made M) i
    obtain ⟨q1, q2, q3, q4⟩ := spin_mul (fun _ : Fin n => s) (made M) k
    induction i using casesD <;> induction k using casesD <;> simp only [p1, p2, p3, p4, q1, q2, q3, q4, m1, m2, m3, m4, m5, m6, m7, m8] <;> ring

/-- **Equal spins leave the square of their number.** -/
theorem equal_spins {s : ℝ} (hs : s ≠ 0) : Module.finrank ℝ (turns fun _ : Fin n => s) = n ^ 2 := by
  let f : (turns fun _ : Fin n => s) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := fun A => Matrix.of fun j l => A.1 (iY j) (iY l) + A.1 (iY j) (iF l)
      map_add' := fun A B => by ext j l; simp only [Submodule.coe_add, Matrix.add_apply, of_apply]; ring
      map_smul' := fun c A => by ext j l; simp only [Submodule.coe_smul, Matrix.smul_apply, of_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨A, hA⟩ h
    have hf : ∀ j l, A (iY j) (iY l) + A (iY j) (iF l) = 0 := fun j l => congrFun (congrFun h j) l
    obtain ⟨rT, rR, cR, e1, e2⟩ := turn_shape (fun _ => hs) hA
    obtain ⟨sk, -, ht⟩ := hA
    have f1 : ∀ j l, A (iF j) (iY l) = -A (iY j) (iF l) := fun j l => mul_left_cancel₀ hs (by linarith [e1 j l])
    have f2 : ∀ j l, A (iF j) (iF l) = A (iY j) (iY l) := fun j l => mul_left_cancel₀ hs (by linarith [e2 j l])
    have sy : ∀ j l, A (iY j) (iF l) = A (iY l) (iF j) := fun j l => by linarith [sk (iY j) (iF l), f1 l j]
    have y0 : ∀ j l, A (iY j) (iY l) = 0 := fun j l => by linarith [hf j l, hf l j, sk (iY j) (iY l), sy j l]
    have z0 : ∀ j l, A (iY j) (iF l) = 0 := fun j l => by linarith [hf j l, y0 j l]
    apply Subtype.ext
    show A = 0
    ext i k
    induction i using casesD with
    | hT => exact rT k
    | hR => exact rR k
    | hY j =>
      induction k using casesD with
      | hT => exact ht _
      | hR => exact cR _
      | hY l => exact y0 j l
      | hF l => exact z0 j l
    | hF j =>
      induction k using casesD with
      | hT => exact ht _
      | hR => exact cR _
      | hY l => show A _ _ = 0; rw [f1, z0, neg_zero]
      | hF l => show A _ _ = 0; rw [f2, y0]
  have sur : Function.Surjective f := fun M => by
    refine ⟨⟨made M, made_mem s M⟩, ?_⟩
    ext j l
    show made M (iY j) (iY l) + made M (iY j) (iF l) = M j l
    obtain ⟨-, -, -, -, m5, m6, -, -⟩ := made_entries M
    rw [m5, m6]; ring
  rw [(LinearEquiv.ofBijective f ⟨inj, sur⟩).finrank_eq, Module.finrank_matrix, Fintype.card_fin, Module.finrank_self]
  ring

/-! ## Eight and one -/

open RH.ThesisCh8.Sept

theorem onHole_apply (A : Matrix (Fin 8) (Fin 8) ℚ) (i j : Fin 8) : onHole A (place.symm i) (place.symm j) = (A i j : ℝ) := by
  simp [onHole]

/-- The octonions' eight are turns of the hole with three equal spins. -/
theorem octonion_turns (s : ℝ) {A : Matrix (Fin 8) (Fin 8) ℚ} (hA : A ∈ stab) : onHole A ∈ turns fun _ : Fin 3 => s := by
  rw [stab_eq_su3] at hA
  refine ⟨fun i j => ?_, ?_, fun i => ?_⟩
  · have e : ((A (place i) (place j) + A (place j) (place i) : ℚ) : ℝ) = ((0 : ℚ) : ℝ) := by rw [hA.2.2.1]
    push_cast at e
    exact e
  · rw [spin_is_e7, Matrix.mul_smul, Matrix.smul_mul, ← onHole_mul, ← onHole_mul, inner_comm hA]
  · show ((A (place i) (place (iT 3)) : ℚ) : ℝ) = 0
    rw [place_T, hA.1, Rat.cast_zero]

theorem onHole_trace (A : Matrix (Fin 8) (Fin 8) ℚ) : (onHole A).trace = (A.trace : ℝ) := by
  rw [Matrix.trace, Matrix.trace, Rat.cast_sum]
  exact Equiv.sum_comp place fun i => ((A i i : ℚ) : ℝ)

/-- The share of a turn that goes with the hole's rotation. -/
def share : Matrix (Fin (2 + (3 + 3))) (Fin (2 + (3 + 3))) ℝ →ₗ[ℝ] ℝ where
  toFun B := (onHole inner7 * B).trace
  map_add' B C := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' c B := by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl

theorem share_octonion {A : Matrix (Fin 8) (Fin 8) ℚ} (hA : A ∈ stab) : share (onHole A) = 0 := by
  rw [stab_eq_su3] at hA
  have e : (inner7 * A).trace = (Jm * A).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_
    by_cases hi : i = 0 ∨ i = 7
    · rcases hi with rfl | rfl
      · rw [hA.1]; ring
      · rw [hA.2.1]; ring
    · simp only [inner7, of_apply, if_neg hi]
  show (onHole inner7 * onHole A).trace = 0
  rw [← onHole_mul, onHole_trace, e, hA.2.2.2.2, Rat.cast_zero]

theorem inner_trace : (inner7 * inner7).trace = -6 := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_eight, inner7, Jm]; norm_num

/-- **The ninth turn is not one of the octonions'**: multiplication by `e₇` on the three planes is no derivation. -/
theorem ninth_not_octonion : inner7 ∉ der := fun h => by
  have m : inner7 ∈ stab := ⟨h, by
    show atE7 inner7 = 0
    funext r
    show inner7 r 7 = (0 : ℚ)
    fin_cases r <;> simp [inner7, Jm]⟩
  have z := share_octonion m
  have e : share (onHole inner7) = ((-6 : ℚ) : ℝ) := by
    show (onHole inner7 * onHole inner7).trace = _
    rw [← onHole_mul, onHole_trace, inner_trace]
  rw [e] at z
  norm_num at z

/-- **Nine are eight and one**: with three equal spins the turns of the hole are the octonions' eight and the hole's own rotation, and nothing but zero is both. -/
theorem eight_and_one {s : ℝ} (hs : s ≠ 0) :
    (turns fun _ : Fin 3 => s) = Submodule.span ℝ (onHole '' (stab : Set (Matrix (Fin 8) (Fin 8) ℚ))) ⊔ Submodule.span ℝ {spinJ fun _ : Fin 3 => s} ∧
      Disjoint (Submodule.span ℝ (onHole '' (stab : Set (Matrix (Fin 8) (Fin 8) ℚ)))) (Submodule.span ℝ {spinJ fun _ : Fin 3 => s}) := by
  set O := Submodule.span ℝ (onHole '' (stab : Set (Matrix (Fin 8) (Fin 8) ℚ))) with hO
  set R := Submodule.span ℝ {spinJ fun _ : Fin 3 => s} with hR
  have sO : O ≤ LinearMap.ker share := Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact share_octonion hA)
  have sJ : share (spinJ fun _ : Fin 3 => s) = -6 * s := by
    rw [spin_is_e7, map_smul]
    show s • (onHole inner7 * onHole inner7).trace = _
    rw [← onHole_mul, onHole_trace, inner_trace, smul_eq_mul]; push_cast; ring
  have dis : Disjoint O R := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
    have z : share (c • spinJ fun _ : Fin 3 => s) = 0 := sO hx
    rw [map_smul, sJ, smul_eq_mul] at z
    have c0 : c = 0 := (mul_eq_zero.1 z).resolve_right (mul_ne_zero (by norm_num) hs)
    rw [c0, zero_smul]
  have le : O ⊔ R ≤ turns fun _ : Fin 3 => s :=
    sup_le (Submodule.span_le.2 (by rintro _ ⟨A, hA, rfl⟩; exact octonion_turns s hA)) (Submodule.span_le.2 (by rintro _ rfl; exact spin_in_turns _ _))
  refine ⟨(Submodule.eq_of_le_of_finrank_le le ?_).symm, dis⟩
  have j0 : (spinJ fun _ : Fin 3 => s) ≠ 0 := fun h => by
    have := sJ
    rw [h, map_zero] at this
    exact hs (by linarith)
  have rR : Module.finrank ℝ R = 1 := finrank_span_singleton j0
  let b : Fin 8 → Matrix (Fin (2 + (3 + 3))) (Fin (2 + (3 + 3))) ℝ := fun k => onHole (derB (Fin.castLE (by norm_num) k))
  have ind : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg l
    have e := congrFun (congrFun hg (place.symm (coordIx (Fin.castLE (by norm_num) l)).1)) (place.symm (coordIx (Fin.castLE (by norm_num) l)).2)
    simp only [b, Matrix.sum_apply, Matrix.smul_apply, onHole_apply, smul_eq_mul] at e
    have d : ∀ k : Fin 8, derB (Fin.castLE (by norm_num) k) (coordIx (Fin.castLE (by norm_num) l)).1 (coordIx (Fin.castLE (by norm_num) l)).2 = if l = k then 1 else 0 := fun k => by
      have := coordF_derB (Fin.castLE (by norm_num : 8 ≤ 14) l) (Fin.castLE (by norm_num : 8 ≤ 14) k)
      simpa [coordF, Fin.ext_iff] using this
    simp only [d, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_one, Rat.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at e
    exact e
  have rO : 8 ≤ Module.finrank ℝ O := by
    have h1 := finrank_span_eq_card ind
    rw [Fintype.card_fin] at h1
    rw [← h1]
    refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span ⟨_, ⟨derB_mem _, ?_⟩, rfl⟩
    show atE7 (derB _) = 0
    funext r
    exact derB_stab _ (by simp) r
  have h := Submodule.finrank_sup_add_finrank_inf_eq O R
  rw [dis.eq_bot, finrank_bot, add_zero, rR] at h
  rw [equal_spins hs, h]
  show 8 + 1 ≤ _ + 1
  exact Nat.add_le_add_right rO 1

end RH.NightMatter.TurnCount

end

#print axioms RH.NightMatter.TurnCount.turn_shape
#print axioms RH.NightMatter.TurnCount.different_spins
#print axioms RH.NightMatter.TurnCount.equal_spins
#print axioms RH.NightMatter.TurnCount.ninth_not_octonion
#print axioms RH.NightMatter.TurnCount.eight_and_one
