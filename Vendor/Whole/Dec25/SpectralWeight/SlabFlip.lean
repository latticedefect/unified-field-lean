import Vendor.Whole.Dec25.SpectralWeight.HeatBath
import Vendor.Whole.Dec25.SpectralWeight.TemporalGauge

/-!
# The flips of the 4D slab with the time links rotated away: fourteen neighbours

The links of `n` steps are `(t, x, i)`, `t ≤ n`. The cells are the time plaquettes `V_l U_l⁻¹` of each step and the spatial
plaquettes of the slices `1, …, n`, each with the full weight `ω.w`.

* `Infl ω τ`: **the influence of one plaquette is at most `τ`**: the law of a link with density `∏ w(g s_k)`, at most six factors,
  moves by at most `τ` in total variation when one staple `s_k` is changed.
* `staple`: a cell through a link is `w(g s)`, `s` made of the other links of the cell (side `L ≥ 2`).
* `star_sum_le`: a link is in at most two time cells and four spatial cells.
* **`slab_moves`**, **`slab_row`**: the influences of the links, with weighted row sums at most `τ (12 + s + 1/s)` for the weight
  `s^{n - t}`: fourteen neighbours at `s = 1`.
* **`slab_decay`**: so two slices `0` change the mean of a function by at most `2 (∑ s^{n-t} ℓ)/s^n`.

Used by name: `edge_injective`, `sliceShift`, `pl1`, `pl2` (`Dec23/TransferOperator/SlabWeight.lean`); `boundary_decay`.
ym_gap's count, with the time links kept, is `18` (`WilsonFlip.sum_kk_le`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.SpectralWeight

open MeasureTheory StatementsV3 Filter Topology Function Finset RH.TransferOperator RH.HurwitzGauge

variable {N n L : ℕ}

/-! ## The influence of a plaquette -/

/-- **The influence of one plaquette is at most `τ`.** -/
def Infl (ω : PlaqWeight N) (τ : ℝ) : Prop :=
  ∀ l : List (SUN N), l.length ≤ 5 → ∀ (a b : SUN N) (φ : SUN N → ℝ) (d : ℝ), Continuous φ → (∀ g g', |φ g - φ g'| ≤ d) →
    |mean (sunHaar N) (fun g => ω.w (g * a) * (l.map fun s => ω.w (g * s)).prod) φ -
      mean (sunHaar N) (fun g => ω.w (g * b) * (l.map fun s => ω.w (g * s)).prod) φ| ≤ τ * d

theorem Infl.nonneg {ω : PlaqWeight N} {τ : ℝ} (h : Infl ω τ) : 0 ≤ τ := by
  have := h [] (by simp) 1 1 (fun _ => 0) 1 continuous_const (by simp)
  simpa using this

theorem Infl.mono {ω : PlaqWeight N} {τ τ' : ℝ} (h : Infl ω τ) (ht : τ ≤ τ') : Infl ω τ' := fun l hl a b φ d hφ hd =>
  (h l hl a b φ d hφ hd).trans (mul_le_mul_of_nonneg_right ht ((abs_nonneg _).trans (hd 1 1)))

theorem Infl.many {ω : PlaqWeight N} {τ : ℝ} (h : Infl ω τ) {P : Type*} [DecidableEq P] {F : Finset P} (hF : F.card ≤ 6)
    (s s' : P → SUN N) {φ : SUN N → ℝ} {d : ℝ} (hφ : Continuous φ) (hd : ∀ g g', |φ g - φ g'| ≤ d) :
    |mean (sunHaar N) (fun g => ∏ p ∈ F, ω.w (g * s p)) φ - mean (sunHaar N) (fun g => ∏ p ∈ F, ω.w (g * s' p)) φ| ≤
      τ * (F.filter fun p => s p ≠ s' p).card * d := by
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd 1 1)
  have key : ∀ T : Finset P, T ⊆ F →
      |mean (sunHaar N) (fun g => ∏ p ∈ F, ω.w (g * s p)) φ -
        mean (sunHaar N) (fun g => ∏ p ∈ F, ω.w (g * T.piecewise s' s p)) φ| ≤ τ * (T.filter fun p => s p ≠ s' p).card * d := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | insert a T ha ih =>
      intro hT
      have haF : a ∈ F := hT (mem_insert_self a T)
      have h1 := ih ((subset_insert a T).trans hT)
      set t := T.piecewise s' s with ht
      have hta : t a = s a := by simp [ht, ha]
      have hins : (insert a T).piecewise s' s = update t a (s' a) := Finset.piecewise_insert _ _ _ a
      by_cases hs : s a = s' a
      · have e : (insert a T).piecewise s' s = t := by rw [hins, ← hs, ← hta, update_eq_self]
        rw [e, filter_insert, if_neg (not_not.2 hs)]
        exact h1
      · have hprod : ∀ (r : P → SUN N) (g : SUN N), ∏ p ∈ F, ω.w (g * r p) =
            ω.w (g * r a) * (((F.erase a).toList.map r).map fun x => ω.w (g * x)).prod := fun r g => by
          rw [← mul_prod_erase F _ haF, List.map_map, ← Finset.prod_map_toList]
          rfl
        have hmap : (F.erase a).toList.map (update t a (s' a)) = (F.erase a).toList.map t :=
          List.map_congr_left fun p hp => update_of_ne (ne_of_mem_erase (Finset.mem_toList.1 hp)) _ _
        have h2 := h ((F.erase a).toList.map t) (by rw [List.length_map, length_toList, card_erase_of_mem haF]; omega)
          (t a) (s' a) φ d hφ hd
        have e1 : (fun g => ω.w (g * t a) * (((F.erase a).toList.map t).map fun x => ω.w (g * x)).prod) =
            fun g => ∏ p ∈ F, ω.w (g * t p) := funext fun g => (hprod t g).symm
        have e2 : (fun g => ω.w (g * s' a) * (((F.erase a).toList.map t).map fun x => ω.w (g * x)).prod) =
            fun g => ∏ p ∈ F, ω.w (g * (insert a T).piecewise s' s p) := funext fun g => by
          rw [hins, hprod (update t a (s' a)) g, hmap, update_self]
        rw [e1, e2] at h2
        rw [filter_insert, if_pos hs, card_insert_of_notMem (fun h => ha (mem_filter.1 h).1)]
        refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
        push_cast; ring
  have h1 := key F Subset.rfl
  have e : (fun g => ∏ p ∈ F, ω.w (g * F.piecewise s' s p)) = fun g => ∏ p ∈ F, ω.w (g * s' p) := funext fun g =>
    prod_congr rfl fun p hp => by rw [Finset.piecewise_eq_of_mem _ _ _ hp]
  rwa [e] at h1

/-! ## Links and cells -/

/-- The links of `n` steps, the time links rotated away. -/
abbrev Lk (n L : ℕ) : Type := Fin (n + 1) × SliceSite L × Fin 3

/-- The cells: the time plaquettes of the steps and the spatial plaquettes of the slices `1, …, n`. -/
abbrev Cl (n L : ℕ) : Type := (Fin n × SliceSite L × Fin 3) ⊕ (Fin n × SliceSite L × Fin 3)

/-- The `k`-th link of a spatial cell. -/
def sEdge (c : Fin n × SliceSite L × Fin 3) (k : Fin 4) : Lk n L :=
  (![(c.1.succ, c.2.1, pl1 c.2.2), (c.1.succ, sliceShift c.2.1 (pl1 c.2.2), pl2 c.2.2),
    (c.1.succ, sliceShift c.2.1 (pl2 c.2.2), pl1 c.2.2), (c.1.succ, c.2.1, pl2 c.2.2)] : Fin 4 → Lk n L) k

theorem sEdge_time (c : Fin n × SliceSite L × Fin 3) (k : Fin 4) : (sEdge c k).1 = c.1.succ := by
  fin_cases k <;> rfl

/-- The upper and the lower link of a time cell. -/
def upL (c : Fin n × SliceSite L × Fin 3) : Lk n L := (c.1.succ, c.2)

def loL (c : Fin n × SliceSite L × Fin 3) : Lk n L := (c.1.castSucc, c.2)

theorem upL_ne_loL (c : Fin n × SliceSite L × Fin 3) : upL c ≠ loL c := fun h => by
  have h1 := congrArg (fun e : Lk n L => e.1.val) h
  simp [upL, loL] at h1

variable [NeZero L]

/-- The links of a cell. -/
def lks : Cl n L → Finset (Lk n L)
  | Sum.inl c => {upL c, loL c}
  | Sum.inr c => univ.image (sEdge c)

/-- The holonomy of a cell. -/
def hl (p : Cl n L) (z : Lk n L → SUN N) : SUN N :=
  match p with
  | Sum.inl c => z (upL c) * (z (loL c))⁻¹
  | Sum.inr c => z (sEdge c 0) * z (sEdge c 1) * (z (sEdge c 2))⁻¹ * (z (sEdge c 3))⁻¹

theorem hl_congr (p : Cl n L) {z z' : Lk n L → SUN N} (h : ∀ j ∈ lks p, z j = z' j) : hl p z = hl p z' := by
  rcases p with c | c
  · have h1 := h (upL c) (by simp [lks])
    have h2 := h (loL c) (by simp [lks])
    simp only [hl, h1, h2]
  · have h1 : ∀ k, z (sEdge c k) = z' (sEdge c k) := fun k => h _ (mem_image_of_mem _ (mem_univ k))
    simp only [hl, h1]

theorem continuous_hl (p : Cl n L) : Continuous fun z : Lk n L → SUN N => hl p z := by
  rcases p with c | c <;> simp only [hl] <;> fun_prop

theorem shift_ne (hL : 2 ≤ L) (x : SliceSite L) (i : Fin 3) : sliceShift x i ≠ x := fun h => by
  have : Fact (1 < L) := ⟨hL⟩
  have h1 : (Pi.single i 1 : SliceSite L) = 0 := by
    have h2 : x + Pi.single i 1 = x + 0 := by rw [add_zero]; exact h
    exact add_left_cancel h2
  have h2 := congrFun h1 i
  simp at h2

theorem pl_ne (j : Fin 3) : pl1 j ≠ pl2 j := by revert j; decide

theorem sEdge_injective (hL : 2 ≤ L) (c : Fin n × SliceSite L × Fin 3) : Injective (sEdge c) := by
  have h1 := shift_ne hL c.2.1 (pl1 c.2.2)
  have h2 := shift_ne hL c.2.1 (pl2 c.2.2)
  have h3 := pl_ne c.2.2
  intro k m h
  fin_cases k <;> fin_cases m <;>
    first
    | rfl
    | (exfalso
       simp only [sEdge, Fin.mk_one, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
         Fin.reduceFinMk, Prod.mk.injEq, true_and] at h
       first
       | exact h3 h.2
       | exact h3 h.2.symm
       | exact h1 h.1
       | exact h1 h.1.symm
       | exact h2 h.1
       | exact h2 h.1.symm
       | exact h3 h
       | exact h3 h.symm)

variable (ω : PlaqWeight N)

theorem w_comm (a b : SUN N) : ω.w (a * b) = ω.w (b * a) := by
  rw [← ω.conj a (b * a)]; congr 1; group

/-- **A cell through a link is `w(g s)`**, `s` made of the other links of the cell. -/
theorem staple (hL : 2 ≤ L) (p : Cl n L) {i : Lk n L} (hi : i ∈ lks p) :
    ∃ s : (Lk n L → SUN N) → SUN N, (∀ z g, ω.w (hl p (update z i g)) = ω.w (g * s z)) ∧
      ∀ z z', (∀ j ∈ lks p, j ≠ i → z j = z' j) → s z = s z' := by
  rcases p with c | c
  · have hne := upL_ne_loL c
    simp only [lks, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · refine ⟨fun z => (z (loL c))⁻¹, fun z g => ?_, fun z z' h => ?_⟩
      · simp only [hl, update_self, update_of_ne hne.symm]
      · simp only [h (loL c) (by simp [lks]) hne.symm]
    · refine ⟨fun z => (z (upL c))⁻¹, fun z g => ?_, fun z z' h => ?_⟩
      · simp only [hl, update_self, update_of_ne hne]
        rw [← ω.inv, mul_inv_rev, inv_inv]
      · simp only [h (upL c) (by simp [lks]) hne]
  · obtain ⟨k, -, rfl⟩ := mem_image.1 hi
    have hinj := sEdge_injective hL c
    have hu : ∀ (z : Lk n L → SUN N) (g : SUN N) (m : Fin 4), m ≠ k → update z (sEdge c k) g (sEdge c m) = z (sEdge c m) :=
      fun z g m hm => update_of_ne (fun h => hm (hinj h)) _ _
    have hz : ∀ z z' : Lk n L → SUN N, (∀ j ∈ lks (Sum.inr c), j ≠ sEdge c k → z j = z' j) → ∀ m, m ≠ k →
        z (sEdge c m) = z' (sEdge c m) := fun z z' h m hm =>
      h _ (mem_image_of_mem _ (mem_univ m)) fun h' => hm (hinj h')
    fin_cases k
    · refine ⟨fun z => z (sEdge c 1) * (z (sEdge c 2))⁻¹ * (z (sEdge c 3))⁻¹, fun z g => ?_, fun z z' h => ?_⟩
      · have h1 := hu z g 1 (by decide)
        have h2 := hu z g 2 (by decide)
        have h3 := hu z g 3 (by decide)
        simp only [Fin.zero_eta, Fin.isValue] at h1 h2 h3 ⊢
        simp only [hl, update_self, h1, h2, h3, mul_assoc]
      · simp only [hz z z' h 1 (by decide), hz z z' h 2 (by decide), hz z z' h 3 (by decide)]
    · refine ⟨fun z => (z (sEdge c 2))⁻¹ * (z (sEdge c 3))⁻¹ * z (sEdge c 0), fun z g => ?_, fun z z' h => ?_⟩
      · have h1 := hu z g 0 (by decide)
        have h2 := hu z g 2 (by decide)
        have h3 := hu z g 3 (by decide)
        simp only [Fin.mk_one, Fin.isValue] at h1 h2 h3 ⊢
        simp only [hl, update_self, h1, h2, h3]
        rw [mul_assoc, mul_assoc, w_comm]; simp only [mul_assoc]
      · simp only [hz z z' h 0 (by decide), hz z z' h 2 (by decide), hz z z' h 3 (by decide)]
    · refine ⟨fun z => (z (sEdge c 1))⁻¹ * (z (sEdge c 0))⁻¹ * z (sEdge c 3), fun z g => ?_, fun z z' h => ?_⟩
      · have h1 := hu z g 0 (by decide)
        have h2 := hu z g 1 (by decide)
        have h3 := hu z g 3 (by decide)
        simp only [Fin.reduceFinMk, Fin.isValue] at h1 h2 h3 ⊢
        simp only [hl, update_self, h1, h2, h3]
        rw [← ω.inv, show (z (sEdge c 0) * z (sEdge c 1) * g⁻¹ * (z (sEdge c 3))⁻¹)⁻¹ =
          z (sEdge c 3) * (g * ((z (sEdge c 1))⁻¹ * (z (sEdge c 0))⁻¹)) by group, w_comm]
        simp only [mul_assoc]
      · simp only [hz z z' h 0 (by decide), hz z z' h 1 (by decide), hz z z' h 3 (by decide)]
    · refine ⟨fun z => z (sEdge c 2) * (z (sEdge c 1))⁻¹ * (z (sEdge c 0))⁻¹, fun z g => ?_, fun z z' h => ?_⟩
      · have h1 := hu z g 0 (by decide)
        have h2 := hu z g 1 (by decide)
        have h3 := hu z g 2 (by decide)
        simp only [Fin.reduceFinMk, Fin.isValue] at h1 h2 h3 ⊢
        simp only [hl, update_self, h1, h2, h3]
        rw [← ω.inv]; congr 1; group
      · simp only [hz z z' h 0 (by decide), hz z z' h 1 (by decide), hz z z' h 2 (by decide)]

/-! ## The count -/

/-- The cells through a link. -/
def star (i : Lk n L) : Finset (Cl n L) := univ.filter fun p => i ∈ lks p

theorem card_dir (d : Fin 3) :
    (univ.filter fun a : Fin 3 × Fin 4 => (![pl1 a.1, pl2 a.1, pl1 a.1, pl2 a.1] : Fin 4 → Fin 3) a.2 = d).card ≤ 4 := by
  revert d; decide

theorem sEdge_dir (c : Fin n × SliceSite L × Fin 3) (k : Fin 4) :
    (sEdge c k).2.2 = (![pl1 c.2.2, pl2 c.2.2, pl1 c.2.2, pl2 c.2.2] : Fin 4 → Fin 3) k := by
  fin_cases k <;> rfl

/-- The spatial cells of a plane whose `k`-th link is given: at most one. -/
theorem sEdge_base {c c' : Fin n × SliceSite L × Fin 3} (hj : c.2.2 = c'.2.2) {k : Fin 4} (h : sEdge c k = sEdge c' k) :
    c = c' := by
  obtain ⟨t, x, j⟩ := c
  obtain ⟨t', x', j'⟩ := c'
  simp only at hj
  subst hj
  have h1 : (Sum.inl (sEdge (t, x, j) k) : SLink n L) = Sum.inl (sEdge (t', x', j) k) := congrArg _ h
  have h2 : ∀ (t : Fin n) (x : SliceSite L), (Sum.inl (sEdge (t, x, j) k) : SLink n L) = edge (t, x, Sum.inr (true, j)) k :=
    fun t x => by fin_cases k <;> rfl
  rw [h2, h2] at h1
  obtain ⟨rfl, rfl⟩ := edge_injective _ _ h1
  rfl

theorem card_spatial (i : Lk n L) : (univ.filter fun c : Fin n × SliceSite L × Fin 3 => i ∈ lks (Sum.inr c)).card ≤ 4 := by
  classical
  have h : (univ.filter fun c : Fin n × SliceSite L × Fin 3 => i ∈ lks (Sum.inr c)) ⊆
      (univ.filter fun a : Fin 3 × Fin 4 => (![pl1 a.1, pl2 a.1, pl1 a.1, pl2 a.1] : Fin 4 → Fin 3) a.2 = i.2.2).biUnion
        fun a => univ.filter fun c : Fin n × SliceSite L × Fin 3 => c.2.2 = a.1 ∧ sEdge c a.2 = i := by
    intro c hc
    obtain ⟨k, -, hk⟩ := mem_image.1 (mem_filter.1 hc).2
    refine mem_biUnion.2 ⟨(c.2.2, k), mem_filter.2 ⟨mem_univ _, ?_⟩, mem_filter.2 ⟨mem_univ _, rfl, hk⟩⟩
    rw [← hk, sEdge_dir]
  refine (card_le_card h).trans ((card_biUnion_le_card_mul _ _ 1 fun a _ => ?_).trans (by simpa using card_dir i.2.2))
  refine card_le_one.2 fun c hc c' hc' => ?_
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hc
  obtain ⟨-, h3, h4⟩ := mem_filter.1 hc'
  exact sEdge_base (h1.trans h3.symm) (h2.trans h4.symm)

/-- **Two time cells and four spatial cells through a link.** -/
theorem star_sum_le (i : Lk n L) (q : Cl n L → ℝ) {b₁ b₂ b₃ : ℝ} (h1 : 0 ≤ b₁) (h2 : 0 ≤ b₂) (h3 : 0 ≤ b₃)
    (hu : ∀ c, upL c = i → q (Sum.inl c) ≤ b₁) (hl : ∀ c, loL c = i → q (Sum.inl c) ≤ b₂)
    (hs : ∀ c, i ∈ lks (Sum.inr c) → q (Sum.inr c) ≤ b₃) : ∑ p ∈ star i, q p ≤ b₁ + b₂ + 4 * b₃ := by
  classical
  unfold star
  rw [sum_filter, Fintype.sum_sum_type]
  refine add_le_add ?_ ?_
  · have hc1 : ∀ f : Fin n × SliceSite L × Fin 3 → Lk n L, Injective f → ∀ b : ℝ, 0 ≤ b →
        ∑ c, (if f c = i then b else 0) ≤ b := fun f hf b hb => by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have : (univ.filter fun c => f c = i).card ≤ 1 := card_le_one.2 fun c hc c' hc' =>
        hf ((mem_filter.1 hc).2.trans (mem_filter.1 hc').2.symm)
      exact mul_le_of_le_one_left hb (by exact_mod_cast this)
    have i1 : Injective (upL : Fin n × SliceSite L × Fin 3 → Lk n L) := fun c c' h => by
      simp only [upL, Prod.mk.injEq, Fin.succ_inj] at h
      exact Prod.ext h.1 h.2
    have i2 : Injective (loL : Fin n × SliceSite L × Fin 3 → Lk n L) := fun c c' h => by
      simp only [loL, Prod.mk.injEq, Fin.castSucc_inj] at h
      exact Prod.ext h.1 h.2
    refine le_trans ?_ (add_le_add (hc1 upL i1 b₁ h1) (hc1 loL i2 b₂ h2))
    rw [← sum_add_distrib]
    refine sum_le_sum fun c _ => ?_
    by_cases hm : i ∈ lks (Sum.inl c)
    · rw [if_pos hm]
      simp only [lks, mem_insert, mem_singleton] at hm
      rcases hm with hm | hm
      · rw [if_pos hm.symm]
        have : 0 ≤ (if loL c = i then b₂ else 0) := by split_ifs <;> simp [h2]
        linarith [hu c hm.symm]
      · rw [if_pos hm.symm (α := ℝ) (c := loL c = i)]
        have : 0 ≤ (if upL c = i then b₁ else 0) := by split_ifs <;> simp [h1]
        linarith [hl c hm.symm]
    · rw [if_neg hm]
      exact add_nonneg (by split_ifs <;> simp [h1]) (by split_ifs <;> simp [h2])
  · rw [← sum_filter]
    refine (sum_le_card_nsmul _ _ b₃ fun c hc => hs c (mem_filter.1 hc).2).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_spatial i) h3

theorem card_star_le (i : Lk n L) : (star i).card ≤ 6 := by
  have h := star_sum_le i (fun _ => 1) (b₁ := 1) (b₂ := 1) (b₃ := 1) zero_le_one zero_le_one zero_le_one
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) fun _ _ => le_rfl
  rw [sum_const, nsmul_eq_mul, mul_one] at h
  have h2 : ((star i).card : ℝ) ≤ (6 : ℕ) := h.trans (by norm_num)
  exact_mod_cast h2

/-! ## The flips of the slab -/

/-- The weight of the slab. -/
def rho (z : Lk n L → SUN N) : ℝ := ∏ p : Cl n L, ω.w (hl p z)

theorem continuous_rho : Continuous (rho (n := n) (L := L) ω) :=
  continuous_finsetProd _ fun p _ => ω.cont.comp (continuous_hl p)

theorem rho_pos (z : Lk n L → SUN N) : 0 < rho ω z := prod_pos fun _ _ => ω.w_pos _

/-- The influence coefficients. -/
def infC (τ : ℝ) (i j : Lk n L) : ℝ := if j = i then 0 else τ * ((star i).filter fun p => j ∈ lks p).card

theorem infC_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (i j : Lk n L) : 0 ≤ infC τ i j := by
  unfold infC; split_ifs
  · exact le_rfl
  · positivity

/-- **The one-link laws of the slab.** -/
theorem slab_moves (hL : 2 ≤ L) {τ : ℝ} (h : Infl ω τ) (J : Finset (Lk n L)) :
    Moves (sunHaar N) (rho (n := n) (L := L) ω) J (infC τ) := by
  classical
  intro i _ j hj z z' hzz φ d hφ hd
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd 1 1)
  have hst : ∀ p : Cl n L, ∃ s : (Lk n L → SUN N) → SUN N, i ∈ lks p →
      ((∀ z g, ω.w (hl p (update z i g)) = ω.w (g * s z)) ∧ ∀ z z', (∀ j ∈ lks p, j ≠ i → z j = z' j) → s z = s z') :=
    fun p => by
      by_cases hp : i ∈ lks p
      · obtain ⟨s, hs⟩ := staple ω hL p hp
        exact ⟨s, fun _ => hs⟩
      · exact ⟨fun _ => 1, fun h => absurd h hp⟩
  choose s hs using hst
  have hfac : ∀ y : Lk n L → SUN N, ∃ A : ℝ, 0 < A ∧ ∀ g, rho ω (update y i g) = A * ∏ p ∈ star i, ω.w (g * s p y) := fun y => by
    refine ⟨∏ p ∈ univ.filter (fun p => ¬ i ∈ lks p), ω.w (hl p y), prod_pos fun _ _ => ω.w_pos _, fun g => ?_⟩
    unfold rho star
    rw [← prod_filter_mul_prod_filter_not univ (fun p => i ∈ lks p), mul_comm]
    refine congrArg₂ (· * ·) (prod_congr rfl fun p hp => ?_) (prod_congr rfl fun p hp => ?_)
    · congr 1
      exact hl_congr p fun k hk => update_of_ne (fun h' : k = i => (mem_filter.1 hp).2 (by rw [← h']; exact hk)) _ _
    · exact (hs p (mem_filter.1 hp).2).1 y g
  obtain ⟨A, hA, hA'⟩ := hfac z
  obtain ⟨B, hB, hB'⟩ := hfac z'
  simp only [hA', hB']
  rw [mean_const_mul _ _ _ hA.ne', mean_const_mul _ _ _ hB.ne']
  refine (h.many (card_star_le i) (fun p => s p z) (fun p => s p z') hφ hd).trans ?_
  unfold infC
  rw [if_neg hj]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ h.nonneg) hd0
  refine Nat.cast_le.2 (card_le_card fun p hp => ?_)
  obtain ⟨hp1, hp2⟩ := mem_filter.1 hp
  refine mem_filter.2 ⟨hp1, ?_⟩
  by_contra hjp
  exact hp2 ((hs p (mem_filter.1 hp1).2).2 z z' fun k hk _ => hzz k fun h' => hjp (h' ▸ hk))

/-- The weight of a link: `s^{n - t}`. -/
def wt (s : ℝ) (i : Lk n L) : ℝ := s ^ (n - i.1.val)

/-- **The weighted row sums**: `τ (s + 1/s + 12)`. -/
theorem slab_row {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 < s) (i : Lk n L) :
    ∑ j, infC τ i j * wt s j ≤ τ * (s + s⁻¹ + 12) * wt s i := by
  classical
  have hw : ∀ j : Lk n L, 0 < wt s j := fun j => pow_pos hs _
  have e : ∑ j, infC τ i j * wt s j = τ * ∑ p ∈ star i, ∑ j ∈ (lks p).erase i, wt s j := by
    have e1 : ∀ j, infC τ i j * wt s j = τ * ∑ p ∈ star i, if j ∈ (lks p).erase i then wt s j else 0 := fun j => by
      unfold infC
      by_cases hj : j = i
      · subst hj; simp
      · rw [if_neg hj]
        simp only [mem_erase, ne_eq, hj, not_false_eq_true, true_and]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_assoc]
    simp only [e1]
    rw [← mul_sum, sum_comm]
    congr 1
    exact sum_congr rfl fun p _ => by rw [sum_ite_mem, univ_inter]
  have hb := star_sum_le i (fun p => ∑ j ∈ (lks p).erase i, wt s j) (b₁ := s * wt s i) (b₂ := s⁻¹ * wt s i)
    (b₃ := 3 * wt s i) (mul_nonneg hs.le (hw i).le) (mul_nonneg (inv_nonneg.2 hs.le) (hw i).le)
    (mul_nonneg (by norm_num) (hw i).le) (fun c hc => ?_) (fun c hc => ?_) fun c hc => ?_
  · rw [e, mul_assoc]
    refine mul_le_mul_of_nonneg_left (hb.trans (le_of_eq (by ring))) hτ
  · subst hc
    have h1 : (lks (Sum.inl c)).erase (upL c) = {loL c} := by
      simp only [lks]
      rw [erase_insert (by simpa using upL_ne_loL c)]
    rw [h1, sum_singleton]
    unfold wt upL loL
    have h2 : n - (c.1.castSucc : Fin (n + 1)).val = (n - (c.1.succ : Fin (n + 1)).val) + 1 := by
      have := c.1.isLt
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [h2, pow_succ, mul_comm]
  · subst hc
    have h1 : (lks (Sum.inl c)).erase (loL c) = {upL c} := by
      simp only [lks]
      rw [Finset.pair_comm, erase_insert (by simpa using (upL_ne_loL c).symm)]
    rw [h1, sum_singleton]
    unfold wt upL loL
    have h2 : n - (c.1.castSucc : Fin (n + 1)).val = (n - (c.1.succ : Fin (n + 1)).val) + 1 := by
      have := c.1.isLt
      simp only [Fin.val_castSucc, Fin.val_succ]; omega
    rw [h2, pow_succ]
    refine le_of_eq ?_
    field_simp
  · have h1 : ∀ j ∈ (lks (Sum.inr c)).erase i, wt s j ≤ wt s i := fun j hj => by
      obtain ⟨k, -, rfl⟩ := mem_image.1 (mem_of_mem_erase hj)
      obtain ⟨m, -, rfl⟩ := mem_image.1 hc
      unfold wt
      rw [sEdge_time, sEdge_time]
    refine (sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hw i).le
    have h2 : (lks (Sum.inr c)).card ≤ 4 := card_image_le.trans (by simp)
    rw [card_erase_of_mem hc]
    exact_mod_cast (show (lks (Sum.inr c)).card - 1 ≤ 3 by omega)

/-- The links after the slice `0`. -/
def later (n L : ℕ) [NeZero L] : Finset (Lk n L) := univ.filter fun i => i.1 ≠ 0

/-- **The slice `0` is forgotten at the rate `1/s` per step**, for `s ≥ 1` with `τ (s + 1/s + 12) < 1`. -/
theorem slab_decay (hL : 2 ≤ L) {τ s : ℝ} (h : Infl ω τ) (hs : 1 ≤ s) (hα : τ * (s + s⁻¹ + 12) < 1)
    {φ : (Lk n L → SUN N) → ℝ} (hφ : Continuous φ) {ℓ : Lk n L → ℝ} (hℓ : OscBound (X := fun _ => SUN N) φ ℓ)
    (hℓ0 : ∀ k, 0 ≤ ℓ k) (y y' : Lk n L → SUN N) :
    |mean (Measure.pi fun _ : Lk n L => sunHaar N) (fun z => rho ω (ov (later n L) y z)) (fun z => φ (ov (later n L) y z)) -
      mean (Measure.pi fun _ : Lk n L => sunHaar N) (fun z => rho ω (ov (later n L) y' z))
        fun z => φ (ov (later n L) y' z)| ≤ 2 * (mass (wt s) ℓ / s ^ n) := by
  have hs0 : 0 < s := by linarith
  refine boundary_decay (sunHaar N) (continuous_rho ω) (rho_pos ω) (slab_moves ω hL h _) (infC_nonneg h.nonneg)
    (fun j _ => one_le_pow₀ hs) (pow_pos hs0 n) (fun j hj => ?_)
    (mul_nonneg h.nonneg (by positivity)) hα (fun i _ => slab_row h.nonneg hs0 i) hφ hℓ hℓ0 y y'
  have : j.1 = 0 := by
    by_contra hne
    exact hj (mem_filter.2 ⟨mem_univ j, hne⟩)
  show s ^ n ≤ s ^ (n - j.1.val)
  rw [this]
  simp

end RH.SpectralWeight

#print axioms RH.SpectralWeight.slab_decay
