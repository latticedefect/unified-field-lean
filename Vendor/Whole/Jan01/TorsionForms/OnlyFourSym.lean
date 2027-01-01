import Vendor.Whole.Jan01.TorsionForms.Laws

/-!
# Only four dimensions, from symmetry alone

`only_four_all` of `CascadeBoxes` takes its equations of gravity to be sums of coefficients that use no direction twice. Here nothing is said of coefficients. A law is asked three things: it is a form, it turns with the frame, and it reads the curvature.

* `EmptyN`: the law is zero on every list of axes. `emptyN_iff`: exactly if its table is zero. `ReadsN`: it reads some curvature.
* `bent ε K`: the curvature that is `K` in every plane.
* `four_one`: in four dimensions such a law has exactly one empty space among those of constant curvature.
* `five_two`: from five on there is such a law with two.
* **`only_four_symmetry`**: from three dimensions on, with any signs of the metric: empty space can carry a wave, and every law that is a form, turns with the frame and reads the curvature has exactly one empty space of constant curvature, **if and only if** the dimension is four. `only_four_lorentz`: with the turns of special relativity that keep the sign of time.

**What it is not.** The empty spaces compared are those of constant curvature, at a point. That the curvature of the one empty space is zero is not said: a law may have a constant of its own (`λ`), and then it is `λ/(3α)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.CascadeBoxes RH.FromSymmetry

variable {m n : ℕ}

/-- The law is zero on all axes. -/
def EmptyN (ε : Fin (m + 1) → ℝ) (Φ : FluxN m) (R : Cu (m + 1)) : Prop := ∀ a (r : Fin m → Fin (m + 1)), Φ a (fun i => ax (r i)) (cuN ε R r) = 0

/-- **The law reads the curvature.** -/
def ReadsN (ε : Fin (m + 1) → ℝ) (Φ : FluxN m) : Prop := ∃ a, ∃ r : Fin m → Fin (m + 1), ∃ R ∈ Alg (m + 1), Φ a (fun i => ax (r i)) (cuN ε R r) ≠ Φ a (fun i => ax (r i)) 0

/-! ## A form is known from its table -/

/-- **A form on `m` of `m + 1` directions is known from its table.** -/
theorem known (B : (Fin (m + 1) → ℝ) [⋀^Fin m]→ₗ[ℝ] ℝ) (h : ∀ d, ∑ q : Fin m → Fin (m + 1), volN d q * B (fun i => ax (q i)) = 0) (r : Fin m → Fin (m + 1)) : B (fun i => ax (r i)) = 0 := by
  by_cases hr : Function.Injective r
  swap
  · exact B.map_eq_zero_of_not_injective _ fun h => hr fun i j hij => h (by show (ax (r i) : Fin (m + 1) → ℝ) = ax (r j); rw [hij])
  obtain ⟨d, hd⟩ := exists_other (s := univ.image r) (lt_of_le_of_lt card_image_le (by simp))
  have hd' : ∀ i, r i ≠ d := fun i e => hd (e ▸ mem_image_of_mem _ (mem_univ i))
  have s := Finset.sum_of_injOn (s := (univ : Finset (Equiv.Perm (Fin m)))) (t := (univ : Finset (Fin m → Fin (m + 1))))
    (f := fun _ => volN d r * B (fun i => ax (r i))) (g := fun q => volN d q * B (fun i => ax (q i)))
    (fun σ => r ∘ σ) (fun σ _ τ _ h => Equiv.ext fun i => hr (congrFun h i)) (fun _ _ => mem_coe.2 (mem_univ _)) (fun q _ hq => ?_) fun σ _ => ?_
  · rw [h d, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at s
    exact (mul_eq_zero.1 ((mul_eq_zero.1 s).resolve_left (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)))).resolve_left (volN_ne hr hd')
  · by_cases q0 : volN d q = 0
    · rw [q0, zero_mul]
    exfalso
    have qi : Function.Injective (Matrix.vecCons d q : Fin (m + 1) → Fin (m + 1)) := by by_contra h; exact q0 (volN_inj h)
    have q1 : Function.Injective q := fun i j h => Fin.succ_injective _ (qi h)
    have q2 : ∀ i, q i ≠ d := fun i e => Fin.succ_ne_zero i (qi e)
    have im : ∀ f : Fin m → Fin (m + 1), Function.Injective f → (∀ i, f i ≠ d) → univ.image f = univ.erase d := fun f hf h => by
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hx; exact mem_erase.2 ⟨h i, mem_univ _⟩
      · rw [card_image_of_injective _ hf, card_erase_of_mem (mem_univ _)]; simp
    have ex : ∀ i, ∃ j, r j = q i := fun i => by
      have : q i ∈ univ.image r := by rw [im r hr hd', ← im q q1 q2]; exact mem_image_of_mem _ (mem_univ _)
      obtain ⟨j, -, hj⟩ := mem_image.1 this; exact ⟨j, hj⟩
    choose f hf using ex
    have fi : Function.Injective f := fun i j hij => q1 (by rw [← hf i, ← hf j, hij])
    exact hq ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 fi), mem_coe.2 (mem_univ _), funext fun i => hf i⟩
  · have e2 := B.map_perm (fun i => (ax (r i) : Fin (m + 1) → ℝ)) σ
    have s : ((Equiv.Perm.sign σ : ℤ) : ℝ) * ((Equiv.Perm.sign σ : ℤ) : ℝ) = 1 := by rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
    show _ = volN d (r ∘ σ) * B ((fun i => (ax (r i) : Fin (m + 1) → ℝ)) ∘ σ)
    rw [volN_perm, e2, Units.smul_def, zsmul_eq_mul]
    linear_combination -(volN d r * B (fun i => ax (r i))) * s

section

variable {ε : Fin (m + 1) → ℝ} {Φ : FluxN m} (hF : IsFormN Φ)
include hF

theorem axes_formN (a : Fin (m + 1)) {R : Cu (m + 1)} (h : R ∈ Alg (m + 1)) : ∃ A : (Fin (m + 1) → ℝ) [⋀^Fin m]→ₗ[ℝ] ℝ, ∀ r : Fin m → Fin (m + 1), Φ a (fun i => ax (r i)) (cuN ε R r) = A fun i => ax (r i) := by
  obtain ⟨A, hA⟩ := hF a (fun q => ax q) (upN ε R) (fun j k => by ext b c; simp only [upN, Matrix.of_apply, Matrix.neg_apply]; rw [h.2.1 b c j k]; ring)
    fun j k => by ext b c; simp only [upN, transpose_apply, Matrix.of_apply, Matrix.neg_apply]; rw [h.1 b c]; ring
  refine ⟨A, fun r => ?_⟩
  rw [← hA]; congr 1
  · funext i; exact (sum_one (fun q => (ax q : Fin (m + 1) → ℝ)) (r i)).symm.trans (sum_congr rfl fun q _ => by simp [one, ax, Pi.single_apply, eq_comm])
  · funext i j; simp [pullY, cuN, ax, ite_smul]

theorem emptyN_iff (hε : ∀ a, ε a ≠ 0) {R : Cu (m + 1)} (h : R ∈ Alg (m + 1)) : EmptyN ε Φ R ↔ starN ε Φ R = 0 := by
  constructor
  · intro h0; ext a d; simp only [starN, Matrix.of_apply, h0 a]; simp
  · intro h0 a r
    obtain ⟨A, hA⟩ := axes_formN (ε := ε) hF a h
    rw [hA]
    refine known A (fun d => ?_) r
    have := congrFun (congrFun h0 a) d
    simp only [starN, Matrix.of_apply, hA, Matrix.zero_apply] at this
    exact (mul_eq_zero.1 this).resolve_left (hε d)

theorem cuN_zero (r : Fin m → Fin (m + 1)) : cuN ε 0 r = 0 := by funext i j; ext b c; simp [cuN, upN]

/-- A law whose table does not change does not read the curvature. -/
theorem reads_star (hε : ∀ a, ε a ≠ 0) (hr : ReadsN ε Φ) : ∃ R ∈ Alg (m + 1), starN ε Φ R ≠ starN ε Φ 0 := by
  obtain ⟨a, r, R, hR, hne⟩ := hr
  refine ⟨R, hR, fun e => hne ?_⟩
  obtain ⟨A, hA⟩ := axes_formN (ε := ε) hF a hR
  obtain ⟨A0, hA0⟩ := axes_formN (ε := ε) hF a (Submodule.zero_mem (Alg (m + 1)))
  have k := known (A - A0) (fun d => ?_) r
  · rw [AlternatingMap.sub_apply, ← hA, ← hA0, cuN_zero hF] at k; linarith
  · have := congrFun (congrFun e a) d
    simp only [starN, Matrix.of_apply, hA, hA0] at this
    simp only [AlternatingMap.sub_apply, mul_sub, sum_sub_distrib]
    exact sub_eq_zero.2 (mul_left_cancel₀ (hε d) this)

end

/-! ## Constant curvature -/

/-- **The curvature that is `K` in every plane**, for the metric with the signs `ε`. -/
def bent (ε : Fin n → ℝ) (K : ℝ) : Cu n := fun a b c d => K * (ε a * dl a c * (ε b * dl b d) - ε a * dl a d * (ε b * dl b c))

theorem dl_symm (x y : Fin n) : dl x y = dl y x := by simp only [dl, eq_comm]

theorem bent_mem (ε : Fin n → ℝ) (K : ℝ) : bent ε K ∈ Alg n := by
  have t : ∀ a b, ε a * dl a b = ε b * dl a b := fun a b => by unfold dl; split_ifs with h <;> [rw [h]; simp]
  refine ⟨fun a b c d => by simp only [bent]; ring, fun a b c d => by simp only [bent]; ring, fun a b c d => ?_⟩
  simp only [bent]; rw [dl_symm d b, dl_symm c b, dl_symm d c]
  linear_combination K * ε a * dl a c * t b d - K * ε a * dl a d * t b c - K * ε a * dl a b * t c d

theorem rup_bent {ε : Fin n → ℝ} (hε : ∀ a, ε a * ε a = 1) (K : ℝ) : rup ε (bent ε K) = con K := by
  funext j k b c
  show ε b * ε c * (K * (ε b * dl b j * (ε c * dl c k) - ε b * dl b k * (ε c * dl c j))) = K * (dl j b * dl k c - dl j c * dl k b)
  rw [dl_symm j b, dl_symm k c, dl_symm j c, dl_symm k b]
  linear_combination K * (dl b j * dl c k - dl b k * dl c j) * (ε c * ε c * hε b + hε c)

/-- **From five dimensions on** there is a law that is a form, turns with the frame under every matrix, reads the curvature, and has two empty spaces of constant curvature. -/
theorem five_two (h5 : 4 ≤ m) {ε : Fin (m + 1) → ℝ} (hε : ∀ a, ε a * ε a = 1) : ∃ Φ : FluxN m, IsFormN Φ ∧ (∀ M, TurnsD Φ M) ∧ ReadsN ε Φ ∧ ∃ K, K ≠ 0 ∧ EmptyN ε Φ (bent ε K) ∧ EmptyN ε Φ (bent ε 0) := by
  have ne : ∀ a, ε a ≠ 0 := fun a e => by have := hε a; rw [e] at this; norm_num at this
  obtain ⟨Φ, h1, h2, h3⟩ := lovelock_there m fun k => if k = 1 ∨ k = 2 then 1 else 0
  have st : ∀ K a d, starN ε Φ (bent ε K) a d = ε d * (lov1 (con K) d a + 1 * lov2 (con K) d a) := fun K a d => by
    rw [h3, rup_bent hε]; congr 1
    have sub : ({1, 2} : Finset ℕ) ⊆ range (m / 2 + 1) := fun k hk => by
      simp only [mem_insert, mem_singleton] at hk; rw [mem_range]; omega
    rw [← sum_subset sub fun k _ hk => by
      simp only [mem_insert, mem_singleton] at hk; rw [if_neg hk, zero_mul], sum_pair (by norm_num)]
    rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl), lovR_one, lovR_two]; ring
  obtain ⟨K, hK, hE⟩ := second_vacuum (n := m + 1) (by omega) one_ne_zero
  have e0 : EmptyN ε Φ (bent ε 0) := (emptyN_iff h1 ne (bent_mem ε 0)).2 (by ext a d; rw [st, lov1_const, lov2_const]; simp)
  refine ⟨Φ, h1, h2, ?_, K, hK, (emptyN_iff h1 ne (bent_mem ε K)).2 (by ext a d; rw [st, hE d a]; simp), e0⟩
  by_contra hr
  have same : ∀ a (r : Fin m → Fin (m + 1)), Φ a (fun i => ax (r i)) (cuN ε (bent ε 1) r) = Φ a (fun i => ax (r i)) 0 := fun a r => by
    by_contra hne; exact hr ⟨a, r, bent ε 1, bent_mem ε 1, hne⟩
  have z : bent ε 0 = 0 := by funext a b c d; simp [bent]
  have e1 : EmptyN ε Φ (bent ε 1) := fun a r => by rw [same]; have := e0 a r; rwa [z, cuN_zero h1] at this
  have := congrFun (congrFun ((emptyN_iff h1 ne (bent_mem ε 1)).1 e1) 0) 0
  rw [st, lov1_const, lov2_const, if_pos rfl, if_pos rfl, Matrix.zero_apply] at this
  have w2 : (0 : ℝ) < ways 2 (0 : Fin (m + 1)) := Nat.cast_pos.2 (ways_pos (by omega) 0)
  have w4 : (0 : ℝ) < ways 4 (0 : Fin (m + 1)) := Nat.cast_pos.2 (ways_pos (by omega) 0)
  exact absurd ((mul_eq_zero.1 this).resolve_left (ne 0)) (by positivity)

/-! ## Four dimensions -/

/-- Three pairs of three directions as a table. -/
def mat3 (z : Fin 3 → Mat 4) : Fin 3 → Fin 3 → Mat 4 := ![![0, z 2, -z 1], ![-z 2, 0, z 0], ![z 1, -z 0, 0]]

/-- A law in four dimensions, read on the three pairs: a law of `FromSymmetry`. -/
def toFlux (Φ : FluxN 3) : Flux := fun a x z => Φ a x (mat3 z)

theorem toFlux_form {Φ : FluxN 3} (h : IsFormN Φ) : IsForm (toFlux Φ) := fun a e Ω h1 h2 => by
  obtain ⟨A, hA⟩ := h a e Ω h1 h2
  refine ⟨A, fun v => ?_⟩
  rw [← hA]; show Φ a _ _ = _; congr 1
  have sk := pullY_skew h1 v
  funext i j
  fin_cases i <;> fin_cases j
  · exact (sk.diag 0).symm
  · rfl
  · exact (sk 2 0).symm
  · exact (sk 0 1).symm
  · exact (sk.diag 1).symm
  · rfl
  · rfl
  · exact (sk 1 2).symm
  · exact (sk.diag 2).symm

theorem toFlux_turns {Φ : FluxN 3} {M : Mat 4} (h : TurnsN Φ M) : TurnsForm (toFlux Φ) M := fun a x z hz => by
  have := h a x (mat3 z) (fun i j => by fin_cases i <;> fin_cases j <;> simp [mat3]) fun i j => by fin_cases i <;> fin_cases j <;> simp [mat3, hz]
  rw [show toFlux Φ a x z = Φ a x (mat3 z) from rfl, ← this]
  refine sum_congr rfl fun b _ => ?_
  show _ * Φ b _ _ = _; congr 2
  funext i j; fin_cases i <;> fin_cases j <;> simp [mat3]

theorem mat3_cu (ε : Fin 4 → ℝ) {R : Cu 4} (h : R ∈ Alg 4) (r : Fin 3 → Fin 4) : mat3 (cu ε R r) = cuN ε R r := by
  have sw := fun j k => up_swap (ε := ε) h j k
  have dg : ∀ j, up ε R j j = 0 := fun j => zero_of_neg (sw j j)
  funext i j
  fin_cases i <;> fin_cases j
  · exact (dg _).symm
  · rfl
  · exact (sw _ _).symm
  · exact (sw _ _).symm
  · exact (dg _).symm
  · rfl
  · rfl
  · exact (sw _ _).symm
  · exact (dg _).symm

theorem toFlux_star {Φ : FluxN 3} (ε : Fin 4 → ℝ) {R : Cu 4} (h : R ∈ Alg 4) : star ε (toFlux Φ) R = starN ε Φ R := by
  ext a d
  have e : ∀ r : Fin 3 → Fin 4, after (ax d) (fun i => ax (r i)) * toFlux Φ a (fun i => ax (r i)) (cu ε R r) = volN d r * Φ a (fun i => ax (r i)) (cuN ε R r) := fun r => by
    rw [toFlux, mat3_cu ε h, after_apply]; rfl
  simp only [RH.FromSymmetry.star, starN, Matrix.of_apply, e]

theorem ric_bent {ε : Fin 4 → ℝ} (hε : ∀ a, ε a * ε a = 1) (K : ℝ) : ric ε (bent ε K) = (3 * K) • diagonal ε ∧ scal ε (bent ε K) = 12 * K := by
  have r : ric ε (bent ε K) = (3 * K) • diagonal ε := by
    ext b d
    have h0 := hε 0; have h1 := hε 1; have h2 := hε 2; have h3 := hε 3
    show ∑ a, ε a * (K * (ε a * dl a a * (ε b * dl b d) - ε a * dl a d * (ε b * dl b a))) = 3 * K * (diagonal ε : Mat 4) b d
    fin_cases b <;> fin_cases d <;> simp [Fin.sum_univ_four, dl] <;> first | linear_combination K * ε 0 * (h1 + h2 + h3) | linear_combination K * ε 1 * (h0 + h2 + h3) | linear_combination K * ε 2 * (h0 + h1 + h3) | linear_combination K * ε 3 * (h0 + h1 + h2)
  refine ⟨r, ?_⟩
  simp only [scal, r, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul, Fin.sum_univ_four]
  linear_combination 3 * K * (hε 0 + hε 1 + hε 2 + hε 3)

/-- **In four dimensions**: exactly one empty space of constant curvature. -/
theorem four_one {ε : Fin 4 → ℝ} (hε : ∀ a, ε a * ε a = 1) {Q : Set (Mat 4)} (hS : Enough ε Q) (hQ : ∀ M ∈ Q, diagonal ε * Mᵀ * diagonal ε ∈ Q) {Φ : FluxN 3} (hF : IsFormN Φ) (hT : ∀ M ∈ Q, TurnsN Φ M) (hr : ReadsN ε Φ) :
    ∃! K : ℝ, EmptyN ε Φ (bent ε K) := by
  have ne : ∀ a, ε a ≠ 0 := fun a e => by have := hε a; rw [e] at this; norm_num at this
  obtain ⟨α, l, h⟩ := flux_einstein hε hS (toFlux_form hF) fun M hM => toFlux_turns (hT _ (hQ M hM))
  have h' : ∀ R ∈ Alg 4, starN ε Φ R = α • ric ε R + (-(α / 2) * scal ε R + l) • diagonal ε := fun R hR => by rw [← toFlux_star ε hR]; exact h ⟨R, hR⟩
  have hα : α ≠ 0 := fun h0 => by
    obtain ⟨R, hR, hne⟩ := reads_star hF ne hr
    refine hne ?_
    rw [h' R hR, h' 0 (Submodule.zero_mem _), h0]; simp
  have s : ∀ K, EmptyN ε Φ (bent ε K) ↔ l - 3 * α * K = 0 := fun K => by
    rw [emptyN_iff hF ne (bent_mem ε K), h' _ (bent_mem ε K), (ric_bent hε K).1, (ric_bent hε K).2]
    have e : α • (3 * K) • (diagonal ε : Mat 4) + (-(α / 2) * (12 * K) + l) • diagonal ε = (l - 3 * α * K) • diagonal ε := by rw [smul_smul, ← add_smul]; congr 1; ring
    rw [e]
    constructor
    · intro h; have := congrFun (congrFun h 0) 0
      rw [Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right (ne 0)
    · intro h; rw [h, zero_smul]
  refine ⟨l / (3 * α), (s _).2 (by field_simp; ring), fun K hK => ?_⟩
  have := (s K).1 hK
  rw [eq_div_iff (mul_ne_zero three_ne_zero hα)]; linarith

/-- The turn back. -/
theorem special_back {ε : Fin n → ℝ} (hε : ∀ a, ε a * ε a = 1) {M : Mat n} (h : M ∈ Special ε) : diagonal ε * Mᵀ * diagonal ε ∈ Special ε := by
  obtain ⟨hT, hd⟩ := h
  have dd : (diagonal ε * diagonal ε : Mat n) = 1 := by rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact hε i
  have NM : diagonal ε * Mᵀ * diagonal ε * M = 1 := by rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, show Mᵀ * diagonal ε * M = diagonal ε from hT, dd]
  have MN := mul_eq_one_comm.1 NM
  obtain ⟨N, hN⟩ : ∃ N, N = diagonal ε * Mᵀ * diagonal ε := ⟨_, rfl⟩
  rw [← hN] at MN ⊢
  constructor
  · have : Nᵀ * (Mᵀ * diagonal ε * M) * N = diagonal ε := by
      calc _ = (M * N)ᵀ * diagonal ε * (M * N) := by rw [transpose_mul]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [MN]; simp
    rwa [show Mᵀ * diagonal ε * M = diagonal ε from hT] at this
  · have := congrArg Matrix.det MN
    rwa [det_mul, hd, one_mul, det_one] at this

/-- **Only four, from symmetry.** From three dimensions on, with any signs of the metric. Let empty space be able to carry a wave, and let every law that is a form, turns with the frame and reads the curvature have exactly one empty space among those of constant curvature. Then the dimension is four, and in four both are so. Nothing is asked of how a law depends on the curvature. -/
theorem only_four_symmetry (h3 : 2 ≤ m) {ε : Fin (m + 1) → ℝ} (hε : ∀ a, ε a * ε a = 1) :
    (Waves ε ∧ ∀ Φ : FluxN m, IsFormN Φ → (∀ M ∈ Special ε, TurnsN Φ M) → ReadsN ε Φ → ∃! K : ℝ, EmptyN ε Φ (bent ε K)) ↔ m + 1 = 4 := by
  constructor
  · rintro ⟨hw, h⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h4 | h4
    · obtain rfl : m = 2 := by omega
      exact no_waves_three hε hw
    · obtain ⟨Φ, f1, f2, f3, K, hK, e1, e0⟩ := five_two (m := m) (by omega) hε
      exact hK ((h Φ f1 (fun M hM => (turnsD_one hM.2).1 (f2 M)) f3).unique e1 e0)
  · intro h
    obtain rfl : m = 3 := by omega
    exact ⟨waves_four hε, fun Φ hF hT hr => four_one hε (enough_special (by norm_num) hε) (fun M hM => special_back hε hM) hF hT hr⟩

/-- The same with the turns of special relativity that keep the sign of time. -/
theorem only_four_lorentz (h3 : 2 ≤ m) (i₀ : Fin (m + 1)) :
    (Waves (lz i₀) ∧ ∀ Φ : FluxN m, IsFormN Φ → (∀ M ∈ Lorentz i₀, TurnsN Φ M) → ReadsN (lz i₀) Φ → ∃! K : ℝ, EmptyN (lz i₀) Φ (bent (lz i₀) K)) ↔ m + 1 = 4 := by
  have hε := lz_sq i₀
  constructor
  · rintro ⟨hw, h⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with h4 | h4
    · obtain rfl : m = 2 := by omega
      exact no_waves_three hε hw
    · obtain ⟨Φ, f1, f2, f3, K, hK, e1, e0⟩ := five_two (m := m) (by omega) hε
      exact hK ((h Φ f1 (fun M hM => (turnsD_one hM.2.1).1 (f2 M)) f3).unique e1 e0)
  · intro h
    obtain rfl : m = 3 := by omega
    exact ⟨waves_four hε, fun Φ hF hT hr => four_one hε (enough_lorentz le_rfl i₀) (fun M hM => turn_back hM) hF hT hr⟩

end RH.TorsionForms
