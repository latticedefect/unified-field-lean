import Vendor.Whole.Jan01.TorsionForms.Expand
import Vendor.Whole.Jan01.FromSymmetry.FluxEmpty
import Vendor.Whole.Dec31.CascadeBoxes.OnlyFourAll

/-!
# In every dimension a law that is a form is a sum of responses

`IsForm` of `FromSymmetry/Natural.lean`, from four dimensions to `m + 1`: a law gives a number for each direction of the frame and every `m` directions of space-time, and what it says of them depends only on the frame and the curvature along them, alternating and linear in each.

* `FluxN`, `IsFormN`, `TurnsN`, `starN`: the law, the two things asked of it, and its table. `isFormN_three`: at `m = 3` a law of `FromSymmetry` is one of these.
* **`form_resp`**: the table is a sum of our responses `RH.CascadeBoxes.Resp` of the orders `0` to `m/2`. Nothing is asked of how the law depends on the curvature: not linear, not a polynomial, not continuous. It comes out a polynomial of degree at most `m/2`, and each term uses no direction twice.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.TorsionForms

open Finset Matrix RH.CascadeBoxes RH.FromSymmetry

variable {m n : ℕ}

/-- A law in `m + 1` dimensions. -/
abbrev FluxN (m : ℕ) := Fin (m + 1) → (Fin m → Fin (m + 1) → ℝ) → (Fin m → Fin m → Mat (m + 1)) → ℝ

/-- **The law is a form.** -/
def IsFormN (Φ : FluxN m) : Prop := ∀ a (e : Fin (m + 1) → Fin (m + 1) → ℝ) (Ω : Fin (m + 1) → Fin (m + 1) → Mat (m + 1)), (∀ i j, Ω j i = -Ω i j) → (∀ i j, (Ω i j)ᵀ = -Ω i j) →
  ∃ A : (Fin (m + 1) → ℝ) [⋀^Fin m]→ₗ[ℝ] ℝ, ∀ v, Φ a (pullX e v) (pullY Ω v) = A v

/-- **The law turns with the frame.** -/
def TurnsN (Φ : FluxN m) (M : Mat (m + 1)) : Prop := ∀ a x (y : Fin m → Fin m → Mat (m + 1)), Skew y → (∀ i j, (y i j)ᵀ = -y i j) →
  ∑ b, M b a * Φ b (fun i => M *ᵥ x i) (fun i j => M * y i j * Mᵀ) = Φ a x y

/-- The curvature along the axes `j, k`, with its first two indices up. -/
def upN (ε : Fin n → ℝ) (R : Cu n) (j k : Fin n) : Mat n := Matrix.of fun b c => ε b * ε c * R b c j k

/-- The curvature along the pairs of some axes. -/
def cuN (ε : Fin n → ℝ) (R : Cu n) (r : Fin m → Fin n) (i j : Fin m) : Mat n := upN ε R (r i) (r j)

/-- The volume of the axis `d` and `m` further axes. -/
def volN (d : Fin (m + 1)) (r : Fin m → Fin (m + 1)) : ℝ := Matrix.det (Matrix.of (Matrix.vecCons (ax d) fun i => ax (r i)) : Mat (m + 1))

/-- **The law as a table.** -/
def starN (ε : Fin (m + 1) → ℝ) (Φ : FluxN m) (R : Cu (m + 1)) : Mat (m + 1) := Matrix.of fun a d => ε d * ∑ r : Fin m → Fin (m + 1), volN d r * Φ a (fun i => ax (r i)) (cuN ε R r)

theorem volN_inj {d : Fin (m + 1)} {r : Fin m → Fin (m + 1)} (h : ¬Function.Injective (Matrix.vecCons d r)) : volN d r = 0 := by
  rw [Function.not_injective_iff] at h
  obtain ⟨i, j, h1, h2⟩ := h
  have e : ∀ i, (Matrix.vecCons (ax d) fun i => ax (r i) : Fin (m + 1) → Fin (m + 1) → ℝ) i = ax ((Matrix.vecCons d r : Fin (m + 1) → Fin (m + 1)) i) := fun i => by refine Fin.cases rfl (fun i => rfl) i
  exact Matrix.det_zero_of_row_eq h2 (by show vecCons _ _ i = vecCons _ _ j; rw [e, e, h1])

/-- The law on the turnings. -/
def toR (Φ : FluxN m) (a : Fin (m + 1)) : Reading m (Fin (m + 1) → ℝ) (Sk (m + 1)) := fun x y => Φ a x fun i j => (y i j).1

theorem IsFormN.form {Φ : FluxN m} (h : IsFormN Φ) (a : Fin (m + 1)) : Form (toR Φ a) := fun e Ω hΩ => by
  obtain ⟨A, hA⟩ := h a e (fun i j => (Ω i j).1) (fun i j => congrArg Subtype.val (hΩ i j)) fun i j => (Ω i j).2
  refine ⟨A, fun v => ?_⟩
  rw [← hA]; show Φ a _ _ = _; congr 1; funext i j
  simp only [pullY, Submodule.coe_sum, Submodule.coe_smul]

/-- The curvature along axes, as turnings. -/
def cuS (ε : Fin n → ℝ) {R : Cu n} (h : R ∈ Alg n) (r : Fin m → Fin n) (i j : Fin m) : Sk n := ⟨cuN ε R r i j, by
  show _ᵀ = -_; ext b c; simp only [cuN, upN, transpose_apply, Matrix.of_apply, Matrix.neg_apply]; rw [h.1 b c]; ring⟩

theorem cuS_skew (ε : Fin n → ℝ) {R : Cu n} (h : R ∈ Alg n) (r : Fin m → Fin n) : Skew (cuS ε h r) := fun i j => by
  refine Subtype.ext ?_; ext b c; show ε b * ε c * R b c (r j) (r i) = -(ε b * ε c * R b c (r i) (r j)); rw [h.2.1 b c (r i) (r j)]; ring

/-- The first of each pair. -/
def firsts (π : Fin m → Fin m) : Finset (Fin m) := univ.filter fun l => l < π l

theorem firsts_card {π : Fin m → Fin m} (h : ∀ l, π (π l) = l) : (firsts π).card < m / 2 + 1 := by
  have h1 : Disjoint (firsts π) ((firsts π).image π) := by
    rw [disjoint_left]; rintro l h1 h2
    obtain ⟨k, hk, rfl⟩ := mem_image.1 h2
    have a := (mem_filter.1 h1).2; have b := (mem_filter.1 hk).2
    rw [h] at a; exact lt_asymm a b
  have h2 : ((firsts π).image π).card = (firsts π).card := card_image_of_injective _ fun a b e => by rw [← h a, e, h]
  have h3 := card_le_univ (firsts π ∪ (firsts π).image π)
  rw [card_union_of_disjoint h1, h2, Fintype.card_fin] at h3
  omega

/-- A sum of products of `k` curvatures that never uses a direction twice is a response. -/
theorem resp_of_sum {Z : Type*} [Fintype Z] {k : ℕ} (e : Fin k → Fin m) (C : Fin n → Fin n → Z → ℝ) (c c' p p' : Fin m → Z → Fin n)
    (alt : ∀ d a z, ¬Function.Injective (dirs d (fun i => c (e i) z) fun i => c' (e i) z) → C d a z = 0) :
    ∃ r : Resp n k, ∀ R d a, r.val R d a = ∑ z, C d a z * ∏ i, R (c (e i) z) (c' (e i) z) (p (e i) z) (p' (e i) z) := by
  refine ⟨⟨fun d x x' a q q' => ∑ z, if x = (fun i => c (e i) z) ∧ x' = (fun i => c' (e i) z) ∧ q = (fun i => p (e i) z) ∧ q' = (fun i => p' (e i) z) then C d a z else 0, fun d x x' a q q' h => ?_⟩, fun R d a => ?_⟩
  · refine sum_eq_zero fun z _ => ?_
    split_ifs with h'
    · rw [h'.1, h'.2.1] at h; exact alt d a z h
    · rfl
  · show ∑ x, ∑ x', ∑ q, ∑ q', (∑ z, _) * _ = _
    simp only [sum_mul]
    have s1 : ∀ x x' q, ∑ q', ∑ z, (if x = (fun i => c (e i) z) ∧ x' = (fun i => c' (e i) z) ∧ q = (fun i => p (e i) z) ∧ q' = (fun i => p' (e i) z) then C d a z else 0) * ∏ i, R (x i) (x' i) (q i) (q' i) =
        ∑ z, if x = (fun i => c (e i) z) ∧ x' = (fun i => c' (e i) z) ∧ q = (fun i => p (e i) z) then C d a z * ∏ i, R (x i) (x' i) (q i) (p' (e i) z) else 0 := fun x x' q => by
      rw [sum_comm]; refine sum_congr rfl fun z _ => ?_
      rw [sum_eq_single (fun i => p' (e i) z) (fun q' _ h => by rw [if_neg fun h' => h h'.2.2.2, zero_mul]) (by simp)]
      split_ifs <;> simp_all
    have s2 : ∀ x x', ∑ q, ∑ z, (if x = (fun i => c (e i) z) ∧ x' = (fun i => c' (e i) z) ∧ q = (fun i => p (e i) z) then C d a z * ∏ i, R (x i) (x' i) (q i) (p' (e i) z) else 0) =
        ∑ z, if x = (fun i => c (e i) z) ∧ x' = (fun i => c' (e i) z) then C d a z * ∏ i, R (x i) (x' i) (p (e i) z) (p' (e i) z) else 0 := fun x x' => by
      rw [sum_comm]; refine sum_congr rfl fun z _ => ?_
      rw [sum_eq_single (fun i => p (e i) z) (fun q' _ h => by rw [if_neg fun h' => h h'.2.2]) (by simp)]
      split_ifs <;> simp_all
    have s3 : ∀ x, ∑ x', ∑ z, (if x = (fun i => c (e i) z) ∧ x' = (fun i => c' (e i) z) then C d a z * ∏ i, R (x i) (x' i) (p (e i) z) (p' (e i) z) else 0) =
        ∑ z, if x = (fun i => c (e i) z) then C d a z * ∏ i, R (x i) (c' (e i) z) (p (e i) z) (p' (e i) z) else 0 := fun x => by
      rw [sum_comm]; refine sum_congr rfl fun z _ => ?_
      rw [sum_eq_single (fun i => c' (e i) z) (fun q' _ h => by rw [if_neg fun h' => h h'.2]) (by simp)]
      split_ifs <;> simp_all
    simp only [s1, s2, s3]
    rw [sum_comm]; refine sum_congr rfl fun z _ => ?_
    rw [sum_eq_single (fun i => c (e i) z) (fun q' _ h => by rw [if_neg h]) (by simp), if_pos rfl]

/-- The components of the curvature along axes: the axes that are alone stay, and each pair brings one curvature. -/
theorem wt_axes (ε : Fin n → ℝ) (R : Cu n) (π : Fin m → Fin m) (r s : Fin m → Fin n) : wt π (fun l => ax (r l)) (cuN ε R r) s =
    (∏ l, if π l = l then ax (r l) (s l) else if l < π l then ε (s l) * ε (s (π l)) else 1) * ∏ l ∈ firsts π, R (s l) (s (π l)) (r l) (r (π l)) := by
  rw [firsts, prod_filter, ← prod_mul_distrib]
  refine prod_congr rfl fun l _ => ?_
  by_cases h1 : π l = l
  · rw [if_pos h1, if_pos h1, if_neg (by rw [h1]; exact lt_irrefl l), mul_one]
  · rw [if_neg h1, if_neg h1]; split_ifs
    · rfl
    · rw [mul_one]

/-- The law on axes, as a sum over pairings and axes. -/
theorem on_axesN {Φ : FluxN m} (hF : IsFormN Φ) (ε : Fin (m + 1) → ℝ) {R : Cu (m + 1)} (h : R ∈ Alg (m + 1)) (a : Fin (m + 1)) (r : Fin m → Fin (m + 1)) :
    Φ a (fun i => ax (r i)) (cuN ε R r) = ∑ π ∈ pairings m, ∑ s, wt π (fun l => ax (r l)) (cuN ε R r) s * tens (toR Φ a) π s := by
  have hl := (hF.form a).row
  have := sum_pairings hl (fun i => ax (r i)) (cuS_skew ε h r)
  rw [show Φ a (fun i => ax (r i)) (cuN ε R r) = toR Φ a (fun i => ax (r i)) (cuS ε h r) from rfl, this]
  exact sum_congr rfl fun π hπ => cut_expand hl (mem_pairings.1 hπ) _ (cuS_skew ε h r)

/-- **In every dimension a law that is a form is a sum of responses**, of the orders `0` to `m/2` in `m + 1` dimensions. -/
theorem form_resp {Φ : FluxN m} (hF : IsFormN Φ) (ε : Fin (m + 1) → ℝ) :
    ∃ r : ∀ k, Resp (m + 1) k, ∀ R ∈ Alg (m + 1), ∀ a d, starN ε Φ R a d = ∑ k ∈ range (m / 2 + 1), (r k).val R d a := by
  -- one pairing
  have one : ∀ (π : Fin m → Fin m) (k : ℕ), ∃ r : Resp (m + 1) k, π ∈ pairings m → ∀ R ∈ Alg (m + 1), ∀ a d, r.val R d a =
      if (firsts π).card = k then ε d * ∑ r : Fin m → Fin (m + 1), volN d r * ∑ s, wt π (fun l => ax (r l)) (cuN ε R r) s * tens (toR Φ a) π s else 0 := fun π k => by
    have zero : ∃ r : Resp (m + 1) k, ∀ R d a, r.val R d a = 0 := ⟨⟨fun _ _ _ _ _ _ => 0, fun _ _ _ _ _ _ _ => rfl⟩, fun R d a => by simp [Resp.val]⟩
    by_cases hπ : π ∈ pairings m
    swap
    · obtain ⟨r, -⟩ := zero; exact ⟨r, fun h => absurd h hπ⟩
    by_cases hk : (firsts π).card = k
    swap
    · obtain ⟨r, hr⟩ := zero; exact ⟨r, fun _ R _ a d => by rw [hr, if_neg hk]⟩
    have inv := mem_pairings.1 hπ
    let e : Fin k ≃ firsts π := ((firsts π).equivFinOfCardEq hk).symm
    have lt : ∀ i, (e i).1 < π (e i).1 := fun i => (mem_filter.1 (e i).2).2
    obtain ⟨r, hr⟩ := resp_of_sum (Z := (Fin m → Fin (m + 1)) × (Fin m → Fin (m + 1))) (fun i => (e i).1)
      (fun d a z => ε d * (volN d z.1 * ((∏ l, if π l = l then ax (z.1 l) (z.2 l) else if l < π l then ε (z.2 l) * ε (z.2 (π l)) else 1) * tens (toR Φ a) π z.2)))
      (fun l z => z.1 l) (fun l z => z.1 (π l)) (fun l z => z.2 l) (fun l z => z.2 (π l)) (fun d a z h => by
        rw [volN_inj fun hi => h ?_, zero_mul, mul_zero]
        let t : Option (Fin k ⊕ Fin k) → Fin (m + 1) := fun o => o.elim 0 (Sum.elim (fun i => (e i).1.succ) fun i => (π (e i).1).succ)
        have ht : Function.Injective t := by
          have ne : ∀ i j, (e i).1 ≠ π (e j).1 := fun i j h => by
            have a := lt i; have b := lt j; rw [h, inv] at a; exact lt_asymm a b
          rintro (_ | i | i) (_ | j | j) hij
          · rfl
          · exact absurd hij (Fin.succ_ne_zero _).symm
          · exact absurd hij (Fin.succ_ne_zero _).symm
          · exact absurd hij (Fin.succ_ne_zero _)
          · exact congrArg (fun i => some (Sum.inl i)) (e.injective (Subtype.ext (Fin.succ_injective _ hij)))
          · exact absurd (Fin.succ_injective _ hij) (ne i j)
          · exact absurd hij (Fin.succ_ne_zero _)
          · exact absurd (Fin.succ_injective _ hij).symm (ne j i)
          · have := congrArg π (Fin.succ_injective _ hij)
            rw [inv, inv] at this
            exact congrArg (fun i => some (Sum.inr i)) (e.injective (Subtype.ext this))
        have : dirs d (fun i => z.1 (e i).1) (fun i => z.1 (π (e i).1)) = Matrix.vecCons d z.1 ∘ t := by
          funext o; rcases o with _ | i | i <;> rfl
        rw [this]; exact hi.comp ht)
    refine ⟨r, fun _ R hR a d => ?_⟩
    rw [hr, if_pos hk, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have : ∏ i, R (q (e i).1) (q (π (e i).1)) (s (e i).1) (s (π (e i).1)) = ∏ l ∈ firsts π, R (s l) (s (π l)) (q l) (q (π l)) := by
      rw [← Finset.prod_coe_sort (firsts π), ← e.prod_comp]
      exact prod_congr rfl fun i _ => alg_pair hR _ _ _ _
    rw [this, wt_axes]; ring
  choose r hr using one
  refine ⟨fun k => ⟨fun a c c' b d d' => ∑ π ∈ pairings m, (r π k).coef a c c' b d d', fun a c c' b d d' h => sum_eq_zero fun π _ => (r π k).alt _ _ _ _ _ _ h⟩, fun R hR a d => ?_⟩
  have v : ∀ k, Resp.val ⟨fun a c c' b d d' => ∑ π ∈ pairings m, (r π k).coef a c c' b d d', fun a c c' b d d' h => sum_eq_zero fun π _ => (r π k).alt _ _ _ _ _ _ h⟩ R d a = ∑ π ∈ pairings m, (r π k).val R d a := fun k => by
    simp only [Resp.val, sum_mul]
    symm
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]; refine sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
  simp only [v]
  rw [sum_comm]
  have g : ∀ π ∈ pairings m, ∑ k ∈ range (m / 2 + 1), (r π k).val R d a = ε d * ∑ r : Fin m → Fin (m + 1), volN d r * ∑ s, wt π (fun l => ax (r l)) (cuN ε R r) s * tens (toR Φ a) π s := fun π hπ => by
    rw [sum_congr rfl fun k _ => hr π k hπ R hR a d, sum_ite_eq, if_pos (mem_range.2 (firsts_card (mem_pairings.1 hπ)))]
  rw [sum_congr rfl g, ← mul_sum, sum_comm]
  show ε d * _ = _
  congr 1; refine sum_congr rfl fun q _ => ?_
  rw [on_axesN hF ε hR, mul_sum]

/-! ## The laws of `FromSymmetry` -/

/-- A law in four dimensions, read on all pairs. -/
def ofFlux (Φ : Flux) : FluxN 3 := fun a x y => Φ a x ![y 1 2, y 2 0, y 0 1]

theorem isFormN_three {Φ : Flux} (h : IsForm Φ) : IsFormN (ofFlux Φ) := fun a e Ω h1 h2 => h a e Ω h1 h2

end RH.TorsionForms
