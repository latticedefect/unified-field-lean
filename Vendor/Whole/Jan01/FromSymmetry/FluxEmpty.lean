import Vendor.Whole.Jan01.FromSymmetry.Natural

/-!
# A flux that turns with the frame, on a space-time

* `flux_known`: a form on three directions of four is known from its table.
* `natural_einstein`: `flux_einstein` for the turns of special relativity that keep the sign of time.
* **`natural_empty`**: a law in four dimensions that is a form, turns with the frame and reads the curvature at all. There is one number `c` such that on every space-time the law is zero in every frame exactly if `Ric = c g`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.FromSymmetry

open Finset Matrix RH.CascadeBoxes RH.GravityLaw RH.GravityLaw.Covariance RH.GravityLaw.Identities
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## A form is known from its table -/

/-- Four different axes have a volume. -/
theorem after_ne {d : Fin 4} {r : Fin 3 → Fin 4} (hr : Function.Injective r) (hd : ∀ i, r i ≠ d) : after (ax d) (fun i => ax (r i)) ≠ 0 := by
  let p : Fin 4 → Fin 4 := Fin.cons d r
  have hp : Function.Injective p := Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hd i hi, hr⟩
  let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective p (Finite.injective_iff_bijective.1 hp)
  have e : (Matrix.of (Matrix.vecCons (ax d) fun i => ax (r i)) : Mat 4) = (1 : Mat 4).submatrix σ id := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.one_apply]
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  rw [after_apply, e, Matrix.det_permute, det_one, mul_one]
  exact_mod_cast Int.cast_ne_zero.2 (Units.ne_zero (Equiv.Perm.sign σ))

/-- The sum over three axes is six times one term. -/
theorem six_times (B : V4 [⋀^Fin 3]→ₗ[ℝ] ℝ) {d : Fin 4} {r : Fin 3 → Fin 4} (hr : Function.Injective r) (hd : ∀ i, r i ≠ d) :
    ∑ q : Fin 3 → Fin 4, after (ax d) (fun i => ax (q i)) * B (fun i => ax (q i)) = 6 * (after (ax d) (fun i => ax (r i)) * B (fun i => ax (r i))) := by
  have h := Finset.sum_of_injOn (s := (univ : Finset (Equiv.Perm (Fin 3)))) (t := (univ : Finset (Fin 3 → Fin 4)))
    (f := fun _ => after (ax d) (fun i => ax (r i)) * B (fun i => ax (r i))) (g := fun q => after (ax d) (fun i => ax (q i)) * B (fun i => ax (q i)))
    (fun σ => r ∘ σ) (fun σ _ τ _ h => Equiv.ext fun i => hr (congrFun h i)) (fun _ _ => mem_coe.2 (mem_univ _)) (fun q _ hq => ?_) (fun σ _ => ?_)
  · rw [← h, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin]; simp [Nat.factorial]
  · by_cases q1 : Function.Injective q
    · by_cases q2 : ∃ i, q i = d
      · obtain ⟨i, hi⟩ := q2
        have : after (ax d) (fun i => ax (q i)) = 0 := by
          rw [after_apply]
          refine Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm ?_
          show ax d = ax (q i)
          rw [hi]
        rw [this, zero_mul]
      · push Not at q2
        have im : ∀ f : Fin 3 → Fin 4, Function.Injective f → (∀ i, f i ≠ d) → univ.image f = univ.erase d := fun f hf h => by
          refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
          · obtain ⟨i, -, rfl⟩ := mem_image.1 hx; exact mem_erase.2 ⟨h i, mem_univ _⟩
          · rw [card_image_of_injective _ hf, card_erase_of_mem (mem_univ _)]; simp
        have ex : ∀ i, ∃ j, r j = q i := fun i => by
          have : q i ∈ univ.image r := by rw [im r hr hd, ← im q q1 q2]; exact mem_image_of_mem _ (mem_univ _)
          obtain ⟨j, -, hj⟩ := mem_image.1 this; exact ⟨j, hj⟩
        choose f hf using ex
        have fi : Function.Injective f := fun i j hij => q1 (by rw [← hf i, ← hf j, hij])
        exact absurd ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 fi), mem_coe.2 (mem_univ _), funext fun i => hf i⟩ hq
    · have : B (fun i => ax (q i)) = 0 := B.map_eq_zero_of_not_injective _ fun h => q1 fun i j hij => h (by show (ax (q i) : V4) = ax (q j); rw [hij])
      rw [this, mul_zero]
  · have e1 := (after (ax d)).map_perm (fun i => (ax (r i) : V4)) σ
    have e2 := B.map_perm (fun i => (ax (r i) : V4)) σ
    have s : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    show _ = after (ax d) ((fun i => (ax (r i) : V4)) ∘ σ) * B ((fun i => (ax (r i) : V4)) ∘ σ)
    rw [e1, e2, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    linear_combination -(after (ax d) (fun i => ax (r i)) * B (fun i => ax (r i))) * s

/-- **A form is known from its table.** -/
theorem flux_known (B : V4 [⋀^Fin 3]→ₗ[ℝ] ℝ) (h : ∀ d, ∑ q : Fin 3 → Fin 4, after (ax d) (fun i => ax (q i)) * B (fun i => ax (q i)) = 0) (r : Fin 3 → Fin 4) : B (fun i => ax (r i)) = 0 := by
  by_cases hr : Function.Injective r
  · obtain ⟨d, hd⟩ := exists_other (s := univ.image r) (lt_of_le_of_lt card_image_le (by simp))
    have hd' : ∀ i, r i ≠ d := fun i e => hd (e ▸ mem_image_of_mem _ (mem_univ i))
    have := h d
    rw [six_times B hr hd'] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (by norm_num))).resolve_left (after_ne hr hd')
  · exact B.map_eq_zero_of_not_injective _ fun h => hr fun i j hij => h (by show (ax (r i) : V4) = ax (r j); rw [hij])

section Law

variable {ε : Fin 4 → ℝ} {Φ : Flux}

/-- The law on the axes, for one curvature, is a form. -/
theorem axes_form (hF : IsForm Φ) (a : Fin 4) {R : Cu 4} (h : R ∈ Alg 4) : ∃ A : V4 [⋀^Fin 3]→ₗ[ℝ] ℝ, ∀ r : Fin 3 → Fin 4, Φ a (fun i => ax (r i)) (cu ε R r) = A (fun i => ax (r i)) := by
  obtain ⟨A, hA⟩ := hF a (fun m => ax m) (up ε R) (fun m k => up_swap h m k) (fun m k => up_anti h m k)
  refine ⟨A, fun r => ?_⟩
  have al : ∀ j k, along (up ε R) (ax j) (ax k) = up ε R j k := fun j k => by
    simp only [along, ax, ite_mul, one_mul, zero_mul, ite_smul, zero_smul, one_smul]; simp
  rw [← hA]; congr 1
  · funext i; exact expand_vec _
  · simp only [pairs, al]; rfl

theorem cu_zero (r : Fin 3 → Fin 4) : cu ε 0 r = 0 := by funext i; fin_cases i <;> (ext b c; simp [cu, up])

/-- The table is zero exactly if the law is zero on every three axes. -/
theorem star_zero_iff (hε : ∀ a, ε a * ε a = 1) (hF : IsForm Φ) {R : Cu 4} (h : R ∈ Alg 4) : star ε Φ R = 0 ↔ ∀ a (r : Fin 3 → Fin 4), Φ a (fun i => ax (r i)) (cu ε R r) = 0 := by
  constructor
  · intro h0 a r
    obtain ⟨A, hA⟩ := axes_form (ε := ε) hF a h
    rw [hA]
    refine flux_known A (fun d => ?_) r
    have := congrFun (congrFun h0 a) d
    simp only [star, Matrix.of_apply, hA, Matrix.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left fun e => by have := hε d; rw [e] at this; norm_num at this
  · intro h0; ext a d; simp [star, h0]

/-- A law whose table does not change with the curvature does not read it. -/
theorem blind (hε : ∀ a, ε a * ε a = 1) (hF : IsForm Φ) (R : Alg 4) (h : star ε Φ R.1 = star ε Φ 0) (a : Fin 4) (r : Fin 3 → Fin 4) : Φ a (fun i => ax (r i)) (cu ε R.1 r) = Φ a (fun i => ax (r i)) 0 := by
  obtain ⟨A, hA⟩ := axes_form (ε := ε) hF a R.2
  obtain ⟨A0, hA0⟩ := axes_form (ε := ε) hF a (Submodule.zero_mem (Alg 4))
  have k := flux_known (A - A0) (fun d => ?_) r
  · rw [AlternatingMap.sub_apply, ← hA, ← hA0, cu_zero] at k; linarith
  · have := congrFun (congrFun h a) d
    simp only [star, Matrix.of_apply, hA, hA0] at this
    simp only [AlternatingMap.sub_apply, mul_sub, sum_sub_distrib]
    have e : ε d ≠ 0 := fun e => by have := hε d; rw [e] at this; norm_num at this
    exact sub_eq_zero.2 (mul_left_cancel₀ e this)

end Law

/-- The turn back is again a turn of special relativity. -/
theorem turn_back {i₀ : Fin 4} {M : Mat 4} (h : M ∈ Lorentz i₀) : diagonal (lz i₀) * Mᵀ * diagonal (lz i₀) ∈ Lorentz i₀ := by
  obtain ⟨hT, hd, h0⟩ := h
  have dd : (diagonal (lz i₀) * diagonal (lz i₀) : Mat 4) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact lz_sq i₀ i
  have NM : diagonal (lz i₀) * Mᵀ * diagonal (lz i₀) * M = 1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, show Mᵀ * diagonal (lz i₀) * M = diagonal (lz i₀) from hT, dd]
  have MN := mul_eq_one_comm.1 NM
  obtain ⟨N, hN⟩ : ∃ N, N = diagonal (lz i₀) * Mᵀ * diagonal (lz i₀) := ⟨_, rfl⟩
  rw [← hN] at MN ⊢
  refine ⟨?_, ?_, ?_⟩
  · have : Nᵀ * (Mᵀ * diagonal (lz i₀) * M) * N = diagonal (lz i₀) := by
      calc _ = (M * N)ᵀ * diagonal (lz i₀) * (M * N) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [MN]; simp
    rwa [show Mᵀ * diagonal (lz i₀) * M = diagonal (lz i₀) from hT] at this
  · have := congrArg Matrix.det MN
    rwa [det_mul, hd, one_mul, det_one] at this
  · rw [hN, mul_diagonal, diagonal_mul, transpose_apply]
    have := lz_sq i₀ i₀
    have e : lz i₀ i₀ * M i₀ i₀ * lz i₀ i₀ = M i₀ i₀ := by linear_combination M i₀ i₀ * this
    rw [e]; exact h0

/-- **Einstein's tensor from the turns of special relativity.** -/
theorem natural_einstein (i₀ : Fin 4) {Φ : Flux} (hF : IsForm Φ) (hQ : ∀ M ∈ Lorentz i₀, TurnsForm Φ M) :
    ∃ α l : ℝ, ∀ R : Alg 4, star (lz i₀) Φ R.1 = α • ric (lz i₀) R.1 + (-(α / 2) * scal (lz i₀) R.1 + l) • diagonal (lz i₀) :=
  flux_einstein (lz_sq i₀) (enough_lorentz le_rfl i₀) hF fun _ hM => hQ _ (turn_back hM)

/-- **Gravity in four dimensions from two properties.** Let a law give a number for every direction of the frame and every three directions of space-time. Let it be a form: what it says of three directions depends only on the frame and the curvature along them. Let it turn with the frame under special relativity. Nothing is asked of how it depends on the frame and the curvature, except that it reads the curvature at all. Then there is one number `c` of the law such that on every space-time the law is zero, in every frame at every point, exactly if `Ric = c g`. -/
theorem natural_empty (i₀ : Fin 4) {Φ : Flux} (hF : IsForm Φ) (hQ : ∀ M ∈ Lorentz i₀, TurnsForm Φ M)
    (reads : ∃ a r, ∃ R : Alg 4, Φ a (fun i => ax (r i)) (cu (lz i₀) R.1 r) ≠ Φ a (fun i => ax (r i)) 0) :
    ∃ c : ℝ, ∀ (g : MetricField 4) (V : Set (Coord 4)) (hV : IsOpen V) (hg : IsMetricOn g V), (∀ p ∈ V, IsLorentzianAt g p) →
      ((∀ p, ∀ hp : p ∈ V, ∀ P : Mat 4, IsUnit P.det → Pᵀ * g p * P = diagonal (lz i₀) → ∀ a (r : Fin 3 → Fin 4), Φ a (fun i => ax (r i)) (cu (lz i₀) (pull P (curv hV hg hp)).1 r) = 0) ↔ IsEinstein g c V) := by
  have hε := lz_sq i₀
  obtain ⟨α, l, h⟩ := natural_einstein i₀ hF hQ
  have hα : α ≠ 0 := fun h0 => by
    obtain ⟨a, r, R, hR⟩ := reads
    refine hR (blind hε hF R ?_ a r)
    have z := h 0
    rw [h R, h0] at *
    rw [show ((0 : Alg 4) : Cu 4) = 0 from rfl] at z
    rw [z]; simp
  have hβ : α + ((4 : ℕ) : ℝ) * (-(α / 2)) ≠ 0 := by
    have : α + ((4 : ℕ) : ℝ) * (-(α / 2)) = -α := by push_cast; ring
    rw [this]; exact neg_ne_zero.2 hα
  refine ⟨-l / (α + ((4 : ℕ) : ℝ) * (-(α / 2))), fun g V hV hg hL => forall₂_congr fun p hp => ?_⟩
  rw [← zero_iff hg hp hα hβ l]
  have at_frame : ∀ P : Mat 4, IsUnit P.det → Pᵀ * g p * P = diagonal (lz i₀) → star (lz i₀) Φ (pull P (curv hV hg hp)).1 = Pᵀ * (α • ricM g p + (-(α / 2) * scalarCurvature g p + l) • g p) * P := fun P hP e => by
    rw [h]
    show α • ric (lz i₀) (pullT P (curv hV hg hp).1) + (-(α / 2) * scal (lz i₀) (pullT P (curv hV hg hp).1) + l) • diagonal (lz i₀) = _
    rw [← ricG_diag hε, ← scG_diag hε, ← e, ricG_pull hP, scG_pull hP, ricG_curv, scG_curv]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  constructor
  · intro h0
    obtain ⟨P, hP, e⟩ := hasSigns_lz (hL p hp) i₀
    refine conj_cancel hP ?_
    rw [← at_frame P hP e, (star_zero_iff hε hF (pull P (curv hV hg hp)).2).2 (h0 P hP e)]; simp
  · intro h0 P hP e
    refine (star_zero_iff hε hF (pull P (curv hV hg hp)).2).1 ?_
    rw [at_frame P hP e, h0]; simp

end RH.FromSymmetry
