import Vendor.Whole.Jan01.FoldedLight.Action

/-!
# `SU(3)` is four lights that act on each other

The eight gluon waves `c ≠ 0` lie on the four lines of `F₉` through `0`, two on each (`four_lines`). `On n f`: the light `f` has only waves on the line of `n`.

* **`four_lights`**: a field of gluons is the sum of four lights, one on each line.
* **`line_plain`**, **`line_wilson`**: on one line the product of the gluons is the plain product, and Wilson's action is that of compact light: one light alone is light, at any size of the field.
* **`centre_on`**: a field with values in the centre lies on every line, so the same holds for it. Light and the bare centre are one case: where the two products agree.
* **`strength`**: the bracket of two waves is `0` on one line, and of square `3` on two different ones. **`mean_two`**: over the nine partners of a gluon wave the square has the mean `2`.
* **`bracket_size`**: for two lights on different lines, the bracket is as large as it can be: over the nine places its size is a third of the product of the two sizes. So it is zero only where one of the two is
  (`bracket_zero`).
* **`bracket_lands`**: and it has no part on either of the two lines: two lights drive the other two.

**What it is not.** No mass and no gap: the action and its one term that light does not have.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

namespace RH.FoldedLight

open Finset Matrix RH.CrystalStep RH.WallFlux RH.HeckeGauge
open scoped ComplexConjugate

/-! ## The four lines -/

/-- One wave on each line: `1`, `i`, `1 + i`, `1 − i`. -/
def rep : Fin 4 → F9 := ![⟨1, 0⟩, ⟨0, 1⟩, ⟨1, 1⟩, ⟨1, -1⟩]

/-- **Every gluon wave lies on one of the four lines and only one, two on each.** -/
theorem four_lines : (∀ c : F9, c ≠ 0 → ∃! i, wedge (rep i) c = 0) ∧ ∀ i, ((univ : Finset F9).filter fun c => c ≠ 0 ∧ wedge (rep i) c = 0).card = 2 := by
  refine ⟨?_, by decide⟩
  have h : ∀ c : F9, c ≠ 0 → ∃ i, wedge (rep i) c = 0 ∧ ∀ j, wedge (rep j) c = 0 → j = i := by decide
  exact fun c hc => h c hc

theorem line_two : ∀ n c : F9, n ≠ 0 → c ≠ 0 → wedge n c = 0 → c = n ∨ c = -n := by decide

theorem wedge_self (c : F9) : wedge c c = 0 := by simp only [wedge]; ring
theorem wedge_swap (c d : F9) : wedge d c = -wedge c d := by simp only [wedge]; ring
theorem wedge_neg_right (c d : F9) : wedge c (-d) = -wedge c d := by simp only [wedge, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]; ring
theorem wedge_neg_left (c d : F9) : wedge (-c) d = -wedge c d := by simp only [wedge, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg]; ring
theorem wedge_add_right (n c d : F9) : wedge n (c + d) = wedge n c + wedge n d := by simp only [wedge, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring
theorem wedge_zero_right (n : F9) : wedge n 0 = 0 := by simp [wedge]

/-- Two waves on one line do not act on each other. -/
theorem same_line {n c d : F9} (hn : n ≠ 0) (hc : wedge n c = 0) (hd : wedge n d = 0) : wedge c d = 0 := by
  by_cases h1 : c = 0
  · subst h1; rw [wedge_swap, wedge_zero_right, neg_zero]
  rcases line_two n c hn h1 hc with h | h
  · rw [h, hd]
  · rw [h, wedge_neg_left, hd, neg_zero]

/-- Two gluon waves on different lines do. -/
theorem two_lines {m n c d : F9} (hmn : wedge m n ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (h1 : wedge m c = 0) (h2 : wedge n d = 0) : wedge c d ≠ 0 := by
  have hm : m ≠ 0 := fun h => hmn (by rw [h, wedge_swap, wedge_zero_right, neg_zero])
  have hn : n ≠ 0 := fun h => hmn (by rw [h, wedge_zero_right])
  rcases line_two m c hm hc h1 with h | h <;> rcases line_two n d hn hd h2 with h' | h' <;> rw [h, h'] <;> simpa [wedge_neg_left, wedge_neg_right] using hmn

/-- Different lines meet only at `0`. -/
theorem lines_meet {m n c : F9} (hmn : wedge m n ≠ 0) (h1 : wedge m c = 0) (h2 : wedge n c = 0) : c = 0 := by
  by_contra hc
  exact two_lines hmn hc hc h1 h2 (wedge_self c)

/-! ## The strength of the bracket -/

theorem wave_swap (c d : F9) : wave d c = conj (wave c d) := by
  rw [← wave_neg, wave_apply, wave_apply]; congr 2
  rw [wedge_neg_left, ← wedge_swap]

/-- **The bracket of two waves has the square `3` if they lie on different lines, and is zero if not.** -/
theorem strength (c d : F9) : Complex.normSq (wave c d - wave d c) = if wedge c d = 0 then 0 else 3 := by
  have h3 := om_cube
  have hs : 1 + om + om ^ 2 = 0 := by
    have := om_prim.geom_sum_eq_zero (by norm_num)
    simpa [sum_range_succ] using this
  have key : ∀ k : ZMod 3, ((Complex.normSq (om ^ (-k).val - om ^ k.val) : ℝ) : ℂ) = if k = 0 then 0 else 3 := fun k => by
    have hc : conj om = om ^ 2 := by
      have h1 := om_unit
      calc conj om = conj om * om ^ 3 := by rw [h3, mul_one]
        _ = conj om * om * om ^ 2 := by ring
        _ = om ^ 2 := by rw [h1, one_mul]
    rw [← Complex.mul_conj, map_sub, map_pow, map_pow, hc]
    have e0 : (-(0 : ZMod 3)).val = 0 := rfl
    have e1 : (-(1 : ZMod 3)).val = 2 := rfl
    have e2 : (-(2 : ZMod 3)).val = 1 := rfl
    fin_cases k
    · show (om ^ (-(0 : ZMod 3)).val - om ^ (0 : ZMod 3).val) * _ = (0 : ℂ)
      rw [show (-(0 : ZMod 3)).val = 0 from rfl, show (0 : ZMod 3).val = 0 from rfl, sub_self, zero_mul]
    · show (om ^ 2 - om ^ 1) * ((om ^ 2) ^ 2 - (om ^ 2) ^ 1) = (3 : ℂ)
      linear_combination (om ^ 3 - om ^ 2 - om + 2) * h3 - hs
    · show (om ^ 1 - om ^ 2) * ((om ^ 2) ^ 1 - (om ^ 2) ^ 2) = (3 : ℂ)
      linear_combination (om ^ 3 - om ^ 2 - om + 2) * h3 - hs
  have h := key (wedge c d)
  rw [wave_apply, wave_apply, wedge_swap c d]
  split_ifs at h ⊢ <;> exact_mod_cast h

/-- **Over the nine partners of a gluon wave the square of the bracket is `18`, on the mean `2`**. For light it is `0`. -/
theorem mean_two {c : F9} (hc : c ≠ 0) : ∑ d, Complex.normSq (wave c d - wave d c) = 18 := by
  simp only [strength]
  rw [sum_ite, sum_const_zero, zero_add, sum_const]
  have h : ∀ c : F9, c ≠ 0 → ((univ : Finset F9).filter fun d => ¬ wedge c d = 0).card = 6 := by decide
  rw [h c hc]; norm_num

/-! ## One light -/

variable {A : Type*} [AddCommGroup A] {u v : A}

variable (u v) in
/-- The light `f` has only waves on the line of `n`. -/
def On (n : F9) (f : A → ℂ) : Prop := ∀ c, wedge n c ≠ 0 → ∀ x, part u v c f x = 0

/-- **On one line the product of the gluons is the plain product.** -/
theorem line_plain {n : F9} (hn : n ≠ 0) {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) (h1 : On u v n f) (h2 : On u v n g) : mst u v f g = fun x => f x * g x := funext fun x => by
  rw [mst_parts hf hg, plain_mul (u := u) (v := v)]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  by_cases hc : wedge n c = 0
  · by_cases hd : wedge n d = 0
    · rw [wave_apply, same_line hn hd hc]; simp
    · rw [h2 d hd]; ring
  · rw [h1 c hc]; ring

theorem on_mst {n : F9} {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) (h1 : On u v n f) (h2 : On u v n g) : On u v n (mst u v f g) := fun e he x => by
  rw [part_mst hf hg]
  refine sum_eq_zero fun c _ => sum_eq_zero fun d _ => ?_
  split_ifs with h
  · by_cases hc : wedge n c = 0
    · have hd : wedge n d ≠ 0 := fun hd => he (by rw [← h, wedge_add_right, hc, hd, add_zero])
      rw [h2 d hd]; ring
    · rw [h1 c hc]; ring
  · rfl

theorem on_conj {n : F9} {f : A → ℂ} (h : On u v n f) : On u v n fun x => conj (f x) := fun c hc x => by
  rw [part_conj, h (-c) (by rw [wedge_neg_right]; exact neg_ne_zero.2 hc), map_zero]

theorem part_step (f : A → ℂ) (c : F9) (a x : A) : part u v c (fun x => f (x + a)) x = part u v c f (x + a) := by
  unfold part; congr 1; exact sum_congr rfl fun y _ => by rw [add_right_comm]

theorem on_step {n : F9} {f : A → ℂ} (h : On u v n f) (a : A) : On u v n fun x => f (x + a) := fun c hc x => by rw [part_step, h c hc]

/-- **A field with values in the centre lies on every line.** -/
theorem centre_on {f : A → ℂ} (h : ∀ x y, f (x + tr u v y) = f x) (n : F9) : On u v n f := fun c hc x => by
  rw [part_turn (c := 0) (fun z => by rw [h, wave_apply]; simp [wedge]), if_neg]
  rintro rfl; exact hc (wedge_zero_right n)

/-- Such a field folds to a number times the unit matrix. -/
theorem centre_fold {f : A → ℂ} (h : ∀ x y, f (x + tr u v y) = f x) (x : A) : lay u v f x = f x • 1 := by
  have h1 : ∀ c, part u v c f x = if 0 = c then f x else 0 := part_turn (c := 0) (fun z => by rw [h, wave_apply]; simp [wedge])
  unfold lay
  simp only [h1, ite_smul, zero_smul]
  rw [sum_ite_eq univ (0 : F9), if_pos (mem_univ _), ew_zero]

variable {e : Fin 4 → A}

/-- **Links on one line: the light round a face is that of compact light.** -/
theorem line_face {n : F9} (hn : n ≠ 0) {w : Fin 4 → A → ℂ} (hw : ∀ μ, IsLight u v (w μ)) (ho : ∀ μ, On u v n (w μ)) (μ ν : Fin 4) (x : A) :
    faceL u v e w μ ν x = w μ x * w ν (x + e μ) * conj (w μ (x + e ν)) * conj (w ν x) := by
  have a1 := step_light (hw ν) (e μ)
  have a2 := on_step (ho ν) (e μ)
  have b1 := conj_light (step_light (hw μ) (e ν))
  have b2 := on_conj (on_step (ho μ) (e ν))
  have c1 := conj_light (hw ν)
  have c2 := on_conj (ho ν)
  unfold faceL
  rw [line_plain hn (half_light hw μ ν) (mst_light b1 c1) (on_mst (hw μ) a1 (ho μ) a2) (on_mst b1 c1 b2 c2), line_plain hn b1 c1 b2 c2]
  unfold half
  rw [line_plain hn (hw μ) a1 (ho μ) a2]; ring

/-- **One light alone is compact light**: links with all their waves on one line have the Wilson action of numbers, at `β/9` on the wide box. The line may be any, and the field of any size. By `centre_on` the same holds
for links in the centre. -/
theorem line_wilson [Fintype A] {s : Finset A} (hs : IsCell u v s) (β : ℝ) {n : F9} (hn : n ≠ 0) {w : Fin 4 → A → ℂ} (hw : ∀ μ, IsLight u v (w μ)) (ho : ∀ μ, On u v n (w μ)) :
    wilsonM e β s (fun μ => lay u v (w μ)) = β / 9 * ∑ x, ∑ p ∈ faces, (1 - (w p.1 x * w p.2 (x + e p.1) * conj (w p.1 (x + e p.2)) * conj (w p.2 x)).re) := by
  rw [wilson_light hs β hw]; unfold wilsonL
  simp only [line_face hn hw ho]

/-- **The bare centre is the same case**: links in the centre have the same action of numbers. -/
theorem centre_wilson [Fintype A] {s : Finset A} (hs : IsCell u v s) (β : ℝ) {w : Fin 4 → A → ℂ} (h : ∀ μ x y, w μ (x + tr u v y) = w μ x) (hw : ∀ μ, IsLight u v (w μ)) :
    wilsonM e β s (fun μ x => w μ x • (1 : M3)) = β / 9 * ∑ x, ∑ p ∈ faces, (1 - (w p.1 x * w p.2 (x + e p.1) * conj (w p.1 (x + e p.2)) * conj (w p.2 x)).re) := by
  rw [← line_wilson hs β (n := rep 0) (by decide) hw fun μ => centre_on (h μ) _]
  congr 1; funext μ x; exact (centre_fold (h μ) x).symm

/-- And it is unitary exactly if its numbers have size one. -/
theorem line_unitary {n : F9} (hn : n ≠ 0) {f : A → ℂ} (hf : IsLight u v f) (ho : On u v n f) : (∀ x, lay u v f x * (lay u v f x)ᴴ = 1) ↔ ∀ x, f x * conj (f x) = 1 := by
  rw [unitary_iff hf, line_plain hn hf (conj_light hf) ho (on_conj ho)]
  exact ⟨fun h x => congrFun h x, fun h => funext h⟩

/-! ## Four lights -/

variable (u v) in
/-- The light on the line `i`. -/
def lit (i : Fin 4) (f : A → ℂ) (x : A) : ℂ := ∑ c, if c ≠ 0 ∧ wedge (rep i) c = 0 then part u v c f x else 0

theorem part_lit {f : A → ℂ} (hf : IsLight u v f) (i : Fin 4) (c : F9) (x : A) : part u v c (lit u v i f) x = if c ≠ 0 ∧ wedge (rep i) c = 0 then part u v c f x else 0 := by
  have h0 : lit u v i f = fun x => ∑ d, (if d ≠ 0 ∧ wedge (rep i) d = 0 then 1 else 0) * part u v d f x := funext fun x => sum_congr rfl fun d _ => by split_ifs <;> simp
  rw [h0, part_sum]
  have h1 : ∀ d, part u v c (fun x => (if d ≠ 0 ∧ wedge (rep i) d = 0 then (1 : ℂ) else 0) * part u v d f x) x = if d = c then (if d ≠ 0 ∧ wedge (rep i) d = 0 then part u v d f x else 0) else 0 := fun d => by
    rw [part_smul, part_turn (h := fun x => part u v d f x) (c := d) (fun z => part_tr hf d z x)]
    split_ifs <;> simp
  simp only [h1]
  rw [sum_ite_eq' univ c, if_pos (mem_univ c)]

theorem lit_on {f : A → ℂ} (hf : IsLight u v f) (i : Fin 4) : On u v (rep i) (lit u v i f) := fun c hc x => by rw [part_lit hf, if_neg fun h => hc h.2]

theorem lit_light {f : A → ℂ} (hf : IsLight u v f) (i : Fin 4) : IsLight u v (lit u v i f) := by
  have k : ∀ w : A, (∀ x, f (x + 3 • w) = f x) → ∀ x, lit u v i f (x + 3 • w) = lit u v i f x := fun w h x => by
    unfold lit part
    refine sum_congr rfl fun c _ => ?_
    have : ∀ y, f (x + 3 • w + tr u v y) = f (x + tr u v y) := fun y => by rw [add_right_comm, h]
    simp only [this]
  exact ⟨k u hf.1, k v hf.2⟩

/-- **A field of gluons is the sum of four lights, one on each line.** -/
theorem four_lights {f : A → ℂ} (h0 : ∀ x, ∑ y, f (x + tr u v y) = 0) (x : A) : f x = ∑ i, lit u v i f x := by
  have hz : part u v 0 f x = 0 := by
    unfold part
    have : ∀ y, wave 0 (-y) = 1 := fun y => by rw [wave_apply]; simp [wedge]
    simp only [this, one_mul]; rw [h0, mul_zero]
  unfold lit
  rw [sum_comm]
  conv_lhs => rw [← sum_part (u := u) (v := v) f x]
  refine sum_congr rfl fun c _ => ?_
  by_cases hc : c = 0
  · subst hc; rw [hz]; simp
  · obtain ⟨i, hi, hu⟩ := four_lines.1 c hc
    rw [sum_eq_single i (fun j _ hj => if_neg fun h => hj (hu j h.2)) fun h => absurd (mem_univ i) h, if_pos ⟨hc, hi⟩]

/-! ## Two lights -/

variable (u v) in
/-- The bracket of two fields of light: the one term that light does not have. -/
def brk (f g : A → ℂ) (x : A) : ℂ := mst u v f g x - mst u v g f x

theorem part_brk {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) (k : F9) (x : A) :
    part u v k (brk u v f g) x = ∑ p : F9 × F9, if p.1 + p.2 = k then (wave p.1 p.2 - wave p.2 p.1) * (part u v p.1 f x * part u v p.2 g x) else 0 := by
  have h0 : part u v k (brk u v f g) x = part u v k (mst u v f g) x - part u v k (mst u v g f) x := by
    unfold part brk; rw [← mul_sub, ← sum_sub_distrib]; congr 1; exact sum_congr rfl fun y _ => mul_sub _ _ _
  rw [h0, part_mst hf hg, part_mst hg hf, sum_comm (s := univ) (t := univ) (f := fun c d => if c + d = k then wave c d * (part u v c g x * part u v d f x) else 0), ← sum_sub_distrib, Fintype.sum_prod_type]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [add_comm d c]
  split_ifs <;> ring

/-- The size over the nine places, by waves. -/
theorem nine_size {h : A → ℂ} (hh : IsLight u v h) (x : A) : ∑ y, Complex.normSq (h (x + tr u v y)) = 9 * ∑ c, Complex.normSq (part u v c h x) := by
  have h1 := nine_sum (conj_light hh) hh (fun _ _ => 1) x
  simp only [one_mul] at h1
  simp only [← plain_mul (u := u) (v := v) (fun x => conj (h x)) h] at h1
  simp only [part_conj] at h1
  have h2 : ∑ c, conj (part u v (-c) h x) * part u v (-c) h x = ∑ c, conj (part u v c h x) * part u v c h x := Equiv.sum_comp (Equiv.neg F9) fun c => conj (part u v c h x) * part u v c h x
  rw [h2] at h1
  have h3 : ∀ z : ℂ, conj z * z = (Complex.normSq z : ℂ) := fun z => by rw [mul_comm, Complex.mul_conj]
  simp only [h3] at h1
  exact_mod_cast h1

/-- If the sums `c + d` are all different where `F` is not zero, nothing cancels. -/
theorem no_cancel (F : F9 × F9 → ℂ) (h : ∀ p q, F p ≠ 0 → F q ≠ 0 → p.1 + p.2 = q.1 + q.2 → p = q) :
    ∑ k, Complex.normSq (∑ p, if p.1 + p.2 = k then F p else 0) = ∑ p, Complex.normSq (F p) := by
  have h1 : ∀ k, Complex.normSq (∑ p, if p.1 + p.2 = k then F p else 0) = ∑ p, if p.1 + p.2 = k then Complex.normSq (F p) else 0 := fun k => by
    by_cases hk : ∃ p, p.1 + p.2 = k ∧ F p ≠ 0
    · obtain ⟨p, hp, hp0⟩ := hk
      have h2 : ∀ q, q ≠ p → q.1 + q.2 = k → F q = 0 := fun q hq hqk => by
        by_contra hq0; exact hq (h q p hq0 hp0 (hqk.trans hp.symm))
      rw [sum_eq_single p (fun q _ hq => by split_ifs with h3; exacts [h2 q hq h3, rfl]) fun h => absurd (mem_univ p) h,
        sum_eq_single p (fun q _ hq => by split_ifs with h3; exacts [by rw [h2 q hq h3, map_zero], rfl]) fun h => absurd (mem_univ p) h, if_pos hp, if_pos hp]
    · push Not at hk
      rw [sum_eq_zero fun p _ => by split_ifs with h3; exacts [hk p h3, rfl], sum_eq_zero fun p _ => by split_ifs with h3; exacts [by rw [hk p h3, map_zero], rfl], map_zero]
  simp only [h1]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => by rw [sum_ite_eq univ, if_pos (mem_univ _)]

theorem mst_brk_light {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) : IsLight u v (brk u v f g) :=
  ⟨fun x => congrArg₂ (· - ·) ((mst_light hf hg).1 x) ((mst_light hg hf).1 x), fun x => congrArg₂ (· - ·) ((mst_light hf hg).2 x) ((mst_light hg hf).2 x)⟩

/-- **Two lights on different lines never let each other be**: over the nine places the size of their bracket is a third of the product of their sizes. -/
theorem bracket_size {m n : F9} (hmn : wedge m n ≠ 0) {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) (h1 : On u v m f) (h2 : On u v n g)
    (f0 : ∀ x, part u v 0 f x = 0) (g0 : ∀ x, part u v 0 g x = 0) (x : A) :
    ∑ y, Complex.normSq (brk u v f g (x + tr u v y)) = 1 / 3 * ((∑ y, Complex.normSq (f (x + tr u v y))) * ∑ y, Complex.normSq (g (x + tr u v y))) := by
  rw [nine_size (mst_brk_light hf hg), nine_size hf, nine_size hg]
  simp only [part_brk hf hg]
  have supp : ∀ p : F9 × F9, (wave p.1 p.2 - wave p.2 p.1) * (part u v p.1 f x * part u v p.2 g x) ≠ 0 → wedge m p.1 = 0 ∧ wedge n p.2 = 0 := fun p hp => by
    constructor
    · by_contra hc; exact hp (by rw [h1 _ hc]; ring)
    · by_contra hc; exact hp (by rw [h2 _ hc]; ring)
  rw [no_cancel (fun p => (wave p.1 p.2 - wave p.2 p.1) * (part u v p.1 f x * part u v p.2 g x)) fun p q hp hq hpq => by
    obtain ⟨a1, a2⟩ := supp p hp
    obtain ⟨b1, b2⟩ := supp q hq
    have k1 : p.1 - q.1 = q.2 - p.2 := by rw [sub_eq_sub_iff_add_eq_add, hpq, add_comm q.2]
    have k2 : p.1 - q.1 = 0 := by
      refine lines_meet hmn ?_ ?_
      · rw [sub_eq_add_neg, wedge_add_right, wedge_neg_right, a1, b1]; ring
      · rw [k1, sub_eq_add_neg, wedge_add_right, wedge_neg_right, a2, b2]; ring
    exact Prod.ext (sub_eq_zero.1 k2) (sub_eq_zero.1 (k1.symm.trans k2)).symm]
  have h3 : ∀ p : F9 × F9, Complex.normSq ((wave p.1 p.2 - wave p.2 p.1) * (part u v p.1 f x * part u v p.2 g x)) = 3 * (Complex.normSq (part u v p.1 f x) * Complex.normSq (part u v p.2 g x)) := fun p => by
    rw [map_mul, map_mul, strength]
    by_cases hc : p.1 = 0
    · rw [hc, f0]; simp
    by_cases hd : p.2 = 0
    · rw [hd, g0]; simp
    by_cases k1 : wedge m p.1 = 0
    · by_cases k2 : wedge n p.2 = 0
      · rw [if_neg (two_lines hmn hc hd k1 k2)]
      · rw [h2 _ k2]; simp
    · rw [h1 _ k1]; simp
  simp only [h3]
  rw [← mul_sum, Fintype.sum_prod_type]
  show 9 * (3 * ∑ c, ∑ d, Complex.normSq (part u v c f x) * Complex.normSq (part u v d g x)) = _
  rw [← sum_mul_sum]; ring

/-- So the bracket is zero over the nine places only if one of the two lights is. -/
theorem bracket_zero {m n : F9} (hmn : wedge m n ≠ 0) {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) (h1 : On u v m f) (h2 : On u v n g)
    (f0 : ∀ x, part u v 0 f x = 0) (g0 : ∀ x, part u v 0 g x = 0) (x : A) (h : ∀ y, brk u v f g (x + tr u v y) = 0) :
    (∀ y, f (x + tr u v y) = 0) ∨ ∀ y, g (x + tr u v y) = 0 := by
  have h3 := bracket_size hmn hf hg h1 h2 f0 g0 x
  simp only [h, map_zero, sum_const_zero] at h3
  have k : ∀ q : A → ℂ, ∑ y, Complex.normSq (q (x + tr u v y)) = 0 → ∀ y, q (x + tr u v y) = 0 := fun q hq y =>
    Complex.normSq_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun y _ => Complex.normSq_nonneg _).1 hq y (mem_univ y))
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_left (by norm_num)) with h4 | h4
  · exact Or.inl (k f h4)
  · exact Or.inr (k g h4)

/-- **Two lights drive the other two**: their bracket has no part on either of their own lines. -/
theorem bracket_lands {m n : F9} (hmn : wedge m n ≠ 0) {f g : A → ℂ} (hf : IsLight u v f) (hg : IsLight u v g) (h1 : On u v m f) (h2 : On u v n g)
    (f0 : ∀ x, part u v 0 f x = 0) (g0 : ∀ x, part u v 0 g x = 0) {k : F9} (hk : wedge m k = 0 ∨ wedge n k = 0) (x : A) : part u v k (brk u v f g) x = 0 := by
  rw [part_brk hf hg]
  refine sum_eq_zero fun p _ => ?_
  split_ifs with hp
  swap; · rfl
  by_cases k1 : wedge m p.1 = 0
  swap; · rw [h1 _ k1]; ring
  by_cases k2 : wedge n p.2 = 0
  swap; · rw [h2 _ k2]; ring
  rw [← hp] at hk
  simp only [wedge_add_right, k1, k2, zero_add, add_zero] at hk
  rcases hk with h3 | h3
  · rw [lines_meet hmn h3 k2, g0]; ring
  · rw [lines_meet hmn k1 h3, f0]; ring

end RH.FoldedLight
