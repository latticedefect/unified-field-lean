import Vendor.Whole.Dec30.WaysJoins.CellLaws

/-!
# When there is a gravitational wave on the lattice: Cayley's cubic

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics".

Waves of the rule of 29 lengths, so of Regge's equation to first order.

* `IsWave`, `BothWays`, `Vacuum`, `Strained`: a field that from site to site only takes on the phase `e^(iK·x)`, that is the same for a way and its reverse, as lengths are, with no curvature on any way, and that strains a cell, which no move of the sites does. The four numbers of `K` may be complex.
* `meanPhase`: the mean phase over each of the three classes of Hurwitz's units. **`cubic_of_wave`**: if there is such a wave, the three mean phases `v, s, c` lie on **`1 − v² − s² − c² + 2 v s c = 0`**, Cayley's cubic surface with four nodes. **`wave_iff_cubic`**: and if they do, there is one, unless `along K` is 0 for all three crosses.
* **`cellWave`**, `cellWave_back`, `cellWave_vacuum`, `cellWave_strain`: the wave itself: a number for each cross, the three with the sum 0, times a wave on the holes with a number for each class, in the kernel of the matrix with 1 on the diagonal and the mean phases beside it (`triple`).
* `along`: what one cross measures of the wave number, for long waves half its square. The strain of the wave is that times the number of the cross.

**What it teaches.** The two threes of `F₄` (`two_threes`) both enter: the wave has one number for each cross and one for each class. The cubic is in the mean phases of the classes alone and is the same when they are exchanged, so triality keeps it.

**Triviality check.** After `strain_law` this is a 3×3 determinant. The content is that 12 lengths, with 4 moves among them, come down to it. The condition on `along` is needed: at `K = 0` the mean phases are `1, 1, 1`, on the cubic, and there is no such wave.
**Not shown.** That a wave with no curvature that strains no cell is a move; and how many waves there are at a point of the cubic. In the numbers the determinant of the 12 lengths without the moves is a constant times the cubic at every rational point tried, and at the points of the cubic tried there is one wave besides the 4 moves; on the diagonals of the cube there are two, and both strain a cell. There all three `along` are 0 and the theorem says nothing.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix RH.ThesisDirac RH.ThesisCh8
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Complex fields -/

/-- The curvature of a way for a field of complex numbers. Its real part is the curvature of the real part, and so for the imaginary part. -/
def curvC (ψ : V4 → V4 → ℂ) (x v : V4) : ℂ := (∑ w ∈ ways, (spoke v w : ℂ) * ψ x w + ∑ p ∈ corners, (rim v p : ℂ) * ψ (x + p.1) (p.2 - p.1)) / 4

/-- The strain of a cell for a field of complex numbers. -/
def strainC (ψ : V4 → V4 → ℂ) (Y : V4) (k : Fin 3) : ℂ := ∑ w ∈ ways, if cross w = k then ∑ z ∈ hurw, if beside w z ∧ onSite (Y - z) then ψ (halved (Y - z)) w else 0 else 0

theorem curvC_re (ψ : V4 → V4 → ℂ) (x v : V4) : (curvC ψ x v).re = wayCurv (fun x v => (ψ x v).re) x v := by
  have h : ∀ z : ℂ, (z / 4).re = z.re / 4 := fun z => by rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_re]
  have m : ∀ (n : ℤ) (z : ℂ), ((n : ℂ) * z).re = n * z.re := fun n z => by simp
  rw [curvC, h, Complex.add_re, Complex.re_sum, Complex.re_sum, wayCurv]; simp only [m]

theorem curvC_im (ψ : V4 → V4 → ℂ) (x v : V4) : (curvC ψ x v).im = wayCurv (fun x v => (ψ x v).im) x v := by
  have h : ∀ z : ℂ, (z / 4).im = z.im / 4 := fun z => by rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, Complex.div_ofReal_im]
  have m : ∀ (n : ℤ) (z : ℂ), ((n : ℂ) * z).im = n * z.im := fun n z => by simp
  rw [curvC, h, Complex.add_im, Complex.im_sum, Complex.im_sum, wayCurv]; simp only [m]

theorem strainC_re (ψ : V4 → V4 → ℂ) (Y : V4) (k : Fin 3) : (strainC ψ Y k).re = strain (fun x v => (ψ x v).re) Y k := by
  rw [strainC, Complex.re_sum, strain]; refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [Complex.re_sum]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
  · simp

theorem strainC_im (ψ : V4 → V4 → ℂ) (Y : V4) (k : Fin 3) : (strainC ψ Y k).im = strain (fun x v => (ψ x v).im) Y k := by
  rw [strainC, Complex.im_sum, strain]; refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [Complex.im_sum]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
  · simp

theorem strain_lawC (ψ : V4 → V4 → ℂ) {Y : V4} (hY : isHole Y) (k l : Fin 3) :
    strainC (curvC ψ) Y k - strainC (curvC ψ) Y l = 4 * (strainC ψ Y k - strainC ψ Y l) + 1 / 2 * ∑ z ∈ hurw, (strainC ψ (Y + z) k - strainC ψ (Y + z) l) := by
  have q : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have f : (4 : ℂ) = ((4 : ℝ) : ℂ) := by push_cast; rfl
  rw [q, f]
  apply Complex.ext
  · have := strain_law (fun x v => (ψ x v).re) hY k l
    simp only [Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum, strainC_re, curvC_re]; exact this
  · have := strain_law (fun x v => (ψ x v).im) hY k l
    simp only [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_sum, strainC_im, curvC_im]; exact this

/-! ## 2. Waves -/

/-- The phase of a wave at a point in half units. The four numbers of `K` may be complex. -/
def phase (K : Fin 4 → ℂ) (y : V4) : ℂ := Complex.exp (Complex.I * ∑ i, K i * y i / 2)

theorem phase_add (K : Fin 4 → ℂ) (y z : V4) : phase K (y + z) = phase K y * phase K z := by
  rw [phase, phase, phase, ← Complex.exp_add, ← mul_add, ← Finset.sum_add_distrib]
  congr 2; exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; push_cast; ring

theorem phase_ne (K : Fin 4 → ℂ) (y : V4) : phase K y ≠ 0 := Complex.exp_ne_zero _

theorem phase_zero (K : Fin 4 → ℂ) : phase K 0 = 1 := by simp [phase]

/-- **A wave**: from site to site a field on the ways only takes on the phase `e^{i K·x}`. -/
def IsWave (K : Fin 4 → ℂ) (ψ : V4 → V4 → ℂ) : Prop := ∀ x v, ψ x v = phase K (x + x) * ψ 0 v

/-- A field that is the same for a way and its reverse, as the length of a link is. -/
def BothWays (ψ : V4 → V4 → ℂ) : Prop := ∀ x, ∀ v ∈ ways, ψ (x + v) (-v) = ψ x v

/-- Empty space: no way has a curvature. -/
def Vacuum (ψ : V4 → V4 → ℂ) : Prop := ∀ x, ∀ v ∈ ways, curvC ψ x v = 0

/-- A field that strains some cell: its strain is not the same in the three crosses. No move of the sites does that (`move_strain`). -/
def Strained (ψ : V4 → V4 → ℂ) : Prop := ∃ Y, isHole Y ∧ ∃ k l, strainC ψ Y k ≠ strainC ψ Y l

theorem wave_at {K : Fin 4 → ℂ} {ψ : V4 → V4 → ℂ} (h : IsWave K ψ) (x y v : V4) : ψ (x + y) v = phase K (x + x) * ψ y v := by
  rw [h (x + y), h y, ← mul_assoc, ← phase_add]; congr 2; abel

theorem curvC_wave {K : Fin 4 → ℂ} {ψ : V4 → V4 → ℂ} (h : IsWave K ψ) (x v : V4) : curvC ψ x v = phase K (x + x) * curvC ψ 0 v := by
  have a : ∀ w, ψ x w = phase K (x + x) * ψ 0 w := h x
  rw [curvC, curvC, mul_div_assoc', mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 2
  · exact Finset.sum_congr rfl fun w _ => by rw [a]; ring
  · exact Finset.sum_congr rfl fun p _ => by rw [wave_at h, zero_add]; ring

theorem strainC_wave {K : Fin 4 → ℂ} {ψ : V4 → V4 → ℂ} (h : IsWave K ψ) {x : V4} (hx : even4 x) (Y : V4) (k : Fin 3) : strainC ψ (x + x + Y) k = phase K (x + x) * strainC ψ Y k := by
  rw [strainC, strainC, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
    rw [show x + x + Y - z = x + x + (Y - z) by abel]; simp only [onSite_add hx]
    split_ifs with e
    · rw [halved_add x e.2, wave_at h]
    · rw [mul_zero]
  · rw [mul_zero]

/-! ## 3. The three classes of holes -/

/-- The class of a hole: `8_v`, `8_s` or `8_c`. -/
def kind (Y : V4) : Fin 3 := if Y 0 % 2 = 0 then 0 else if (Y 0 + Y 1 + Y 2 + Y 3) % 4 = 0 then 1 else 2

/-- The 8 of Hurwitz's units in a class. -/
def eight : Fin 3 → Finset V4 := ![q8, spinE, spinO]

theorem spine_parity (c : Fin 3) : (spine c 0 % 2 = 0 ↔ c = 0) ∧ ((spine c 0 + spine c 1 + spine c 2 + spine c 3) % 4 = 0 ↔ c = 1) ∧ ¬ onSite (spine c) := by revert c; decide

theorem kind_spine {x : V4} (hx : even4 x) (c : Fin 3) : kind (x + x + spine c) = c ∧ ¬ onSite (x + x + spine c) := by
  refine ⟨?_, by rw [onSite_add hx]; exact (spine_parity c).2.2⟩
  have a : (x + x + spine c) 0 % 2 = spine c 0 % 2 := by simp only [Pi.add_apply]; omega
  have b : ((x + x + spine c) 0 + (x + x + spine c) 1 + (x + x + spine c) 2 + (x + x + spine c) 3) % 4 = (spine c 0 + spine c 1 + spine c 2 + spine c 3) % 4 := by
    simp only [Pi.add_apply, even4] at *; omega
  rw [kind, a, b]; clear a b; revert c; decide

/-- A step by a unit of Hurwitz from a hole: a unit of the same class leads to a site, and one of another class to a hole of the third class. -/
theorem steps : ∀ c d : Fin 3, ∀ z ∈ eight d, if c = d then onSite (spine c + z) else ¬ onSite (spine c + z) ∧ kind (spine c + z) = -c - d ∧ ((spine c + z) 0 % 2 = (spine c + z) 1 % 2 ∧ (spine c + z) 1 % 2 = (spine c + z) 2 % 2 ∧ (spine c + z) 2 % 2 = (spine c + z) 3 % 2) := by
  decide +kernel

theorem spine_vals : (spine 0 0 = 2 ∧ spine 0 1 = 0 ∧ spine 0 2 = 0 ∧ spine 0 3 = 0) ∧ (spine 1 0 = 1 ∧ spine 1 1 = 1 ∧ spine 1 2 = 1 ∧ spine 1 3 = 1) ∧ (spine 2 0 = 1 ∧ spine 2 1 = 1 ∧ spine 2 2 = 1 ∧ spine 2 3 = -1) := by decide

theorem hole_at {Y : V4} (c : Fin 3) (h : onSite (Y - spine c)) : ∃ x, even4 x ∧ Y = x + x + spine c := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  refine ⟨halved (Y - spine c), ?_, ?_⟩
  · simp only [even4, halved, Pi.sub_apply] at *; omega
  · funext i; simp only [halved, Pi.add_apply, Pi.sub_apply] at *; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem hole_of {Y : V4} (h : Y 0 % 2 = Y 1 % 2 ∧ Y 1 % 2 = Y 2 % 2 ∧ Y 2 % 2 = Y 3 % 2) (n : ¬ onSite Y) : ∃ x, even4 x ∧ Y = x + x + spine (kind Y) := by
  obtain ⟨⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩, ⟨c0, c1, c2, c3⟩⟩ := spine_vals
  refine hole_at _ ?_
  unfold onSite at n ⊢
  simp only [Pi.sub_apply]
  by_cases e : Y 0 % 2 = 0
  · rw [show kind Y = 0 by rw [kind, if_pos e], a0, a1, a2, a3]; omega
  · by_cases f : (Y 0 + Y 1 + Y 2 + Y 3) % 4 = 0
    · rw [show kind Y = 1 by rw [kind, if_neg e, if_pos f], b0, b1, b2, b3]; omega
    · rw [show kind Y = 2 by rw [kind, if_neg e, if_neg f], c0, c1, c2, c3]; omega

theorem sum_eight {M : Type*} [AddCommMonoid M] (f : V4 → M) : ∑ z ∈ hurw, f z = ∑ d, ∑ z ∈ eight d, f z := by
  obtain ⟨h, a, b, c, -⟩ := short_triplet
  rw [h, Finset.sum_union (Finset.disjoint_union_left.2 ⟨b, c⟩), Finset.sum_union a, Fin.sum_univ_three]; rfl

/-- **The mean phase over one of the three classes** of Hurwitz's units. -/
def meanPhase (K : Fin 4 → ℂ) (d : Fin 3) : ℂ := (∑ z ∈ eight d, phase K z) / 8

/-- What the curvature does with a wave on the holes: three numbers, one for each class, and off the diagonal the mean phase over the third class. -/
def triple (K : Fin 4 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![1, meanPhase K 2, meanPhase K 1; meanPhase K 2, 1, meanPhase K 0; meanPhase K 1, meanPhase K 0, 1]

/-- A wave on the holes. -/
def onHoles (K : Fin 4 → ℂ) (B : Fin 3 → ℂ) (Y : V4) : ℂ := if onSite Y then 0 else B (kind Y) * phase K Y

theorem spread_wave (K : Fin 4 → ℂ) (B : Fin 3 → ℂ) (c : Fin 3) : 4 * onHoles K B (spine c) + 1 / 2 * ∑ z ∈ hurw, onHoles K B (spine c + z) = 4 * phase K (spine c) * (triple K *ᵥ B) c := by
  have o : onHoles K B (spine c) = B c * phase K (spine c) := by
    have := kind_spine (x := 0) (by simp [even4]) c
    simp only [add_zero, zero_add] at this; rw [onHoles, if_neg this.2, this.1]
  have s : ∀ d, ∑ z ∈ eight d, onHoles K B (spine c + z) = if c = d then 0 else 8 * phase K (spine c) * B (-c - d) * meanPhase K d := fun d => by
    split_ifs with e
    · refine Finset.sum_eq_zero fun z hz => ?_
      have := steps c d z hz; rw [if_pos e] at this; rw [onHoles, if_pos this]
    · rw [meanPhase, mul_div_assoc', mul_assoc, mul_assoc, mul_div_cancel_left₀ _ (by norm_num : (8 : ℂ) ≠ 0), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z hz => ?_
      have := steps c d z hz; rw [if_neg e] at this; rw [onHoles, if_neg this.1, this.2.1, phase_add]; ring
  rw [o, sum_eight, Fin.sum_univ_three, s, s, s]
  fin_cases c <;> simp [triple, Matrix.mulVec, dotProduct, Fin.sum_univ_three, show ((-1 : Fin 3) - 2) = 0 by decide, show (-(1 : Fin 3)) = 2 by decide, show (-(2 : Fin 3)) = 1 by decide, show (-(2 : Fin 3) - 1) = 0 by decide] <;> ring

/-! ## 4. When there is a wave -/

/-- **Cayley's cubic** in the three mean phases. -/
def cayley (a b c : ℂ) : ℂ := 1 - a ^ 2 - b ^ 2 - c ^ 2 + 2 * a * b * c

theorem triple_det (K : Fin 4 → ℂ) : (triple K).det = cayley (meanPhase K 0) (meanPhase K 1) (meanPhase K 2) := by
  rw [triple, Matrix.det_fin_three, cayley]; simp; ring

theorem strain_site (ψ : V4 → V4 → ℂ) {Y : V4} (hY : onSite Y) (k : Fin 3) : strainC ψ Y k = 0 := by
  rw [strainC]; refine Finset.sum_eq_zero fun w _ => ?_
  split_ifs
  · refine Finset.sum_eq_zero fun z hz => if_neg fun h => ?_
    have : ¬ onSite z := (by decide +kernel : ∀ z ∈ hurw, ¬ onSite z) z hz
    apply this; have := h.2; simp only [onSite, Pi.sub_apply] at *; omega
  · rfl

/-- **A wave of empty space that strains a cell lies on Cayley's cubic.** -/
theorem cubic_of_wave {K : Fin 4 → ℂ} {ψ : V4 → V4 → ℂ} (h : IsWave K ψ) (v : Vacuum ψ) (s : Strained ψ) : cayley (meanPhase K 0) (meanPhase K 1) (meanPhase K 2) = 0 := by
  obtain ⟨Y, ⟨x, hx, c, rfl⟩, k, l, ne⟩ := s
  let E : V4 → ℂ := fun Y => strainC ψ Y k - strainC ψ Y l
  let B : Fin 3 → ℂ := fun c => E (spine c) / phase K (spine c)
  have t : ∀ {x}, even4 x → ∀ Y, E (x + x + Y) = phase K (x + x) * E Y := fun hx Y => by simp only [E, strainC_wave h hx]; ring
  have e : ∀ {Y}, (Y 0 % 2 = Y 1 % 2 ∧ Y 1 % 2 = Y 2 % 2 ∧ Y 2 % 2 = Y 3 % 2) → E Y = onHoles K B Y := fun {Y} hp => by
    by_cases o : onSite Y
    · rw [onHoles, if_pos o]; simp only [E, strain_site ψ o, sub_self]
    · obtain ⟨x, hx, hY⟩ := hole_of hp o
      rw [onHoles, if_neg o]
      generalize kind Y = c at hY ⊢
      rw [hY, t hx, phase_add K (x + x) (spine c)]; simp only [B]
      have := phase_ne K (spine c); field_simp
  have z : ∀ c, (triple K *ᵥ B) c = 0 := fun c => by
    have w := strain_lawC ψ (Y := spine c) ⟨0, by simp [even4], c, by simp⟩ k l
    have cz : ∀ k, strainC (curvC ψ) (spine c) k = 0 := fun k => by
      rw [strainC]; refine Finset.sum_eq_zero fun w hw => ?_
      split_ifs
      · exact Finset.sum_eq_zero fun z _ => by split_ifs; exacts [v _ w hw, rfl]
      · rfl
    rw [cz, cz, sub_self] at w
    have p : ∀ z ∈ hurw, strainC ψ (spine c + z) k - strainC ψ (spine c + z) l = onHoles K B (spine c + z) := fun z hz => e ((by decide +kernel : ∀ c, ∀ z ∈ hurw, (spine c + z) 0 % 2 = (spine c + z) 1 % 2 ∧ (spine c + z) 1 % 2 = (spine c + z) 2 % 2 ∧ (spine c + z) 2 % 2 = (spine c + z) 3 % 2) c z hz)
    have q : strainC ψ (spine c) k - strainC ψ (spine c) l = onHoles K B (spine c) := e ((by decide +kernel : ∀ c, spine c 0 % 2 = spine c 1 % 2 ∧ spine c 1 % 2 = spine c 2 % 2 ∧ spine c 2 % 2 = spine c 3 % 2) c)
    rw [Finset.sum_congr rfl p, q, spread_wave] at w
    rcases mul_eq_zero.1 w.symm with w | w
    · exact absurd w (mul_ne_zero (by norm_num) (phase_ne _ _))
    · exact w
  rw [← triple_det]
  refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨B, fun b => ne ?_, funext z⟩
  have b0 : E (spine c) = 0 := by
    have := congrFun b c; simp only [B, Pi.zero_apply, div_eq_zero_iff, phase_ne, or_false] at this; exact this
  have := t hx (spine c); rw [b0, mul_zero] at this; exact sub_eq_zero.1 this

/-- **The square of the wave number along one cross.** The four lines of a cross are at right angles; this is what the Laplacian of that square grid gives. -/
def along (K : Fin 4 → ℂ) (k : Fin 3) : ℂ := ∑ r ∈ ways, if cross r = k then (1 - phase K (r + r)) / 4 else 0

/-- A field that comes from the holes, for complex numbers on the holes. -/
def holeC (c : Fin 3 → ℝ) (u : V4 → ℂ) (x v : V4) : ℂ := c (cross v) * ∑ z ∈ hurw, if beside v z then u (x + x + z) else 0

theorem holeC_re (c : Fin 3 → ℝ) (u : V4 → ℂ) (x v : V4) : (holeC c u x v).re = holeField c (fun y => (u y).re) x v := by
  rw [holeC, Complex.re_ofReal_mul, Complex.re_sum, holeField]; congr 1; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp

theorem holeC_im (c : Fin 3 → ℝ) (u : V4 → ℂ) (x v : V4) : (holeC c u x v).im = holeField c (fun y => (u y).im) x v := by
  rw [holeC, Complex.im_ofReal_mul, Complex.im_sum, holeField]; congr 1; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp

theorem hole_curvC {c : Fin 3 → ℝ} (hc : c 0 + c 1 + c 2 = 0) (u : V4 → ℂ) {x : V4} (hx : even4 x) {v : V4} (hv : v ∈ ways) :
    curvC (holeC c u) x v = holeC c (fun Y => 4 * u Y + 1 / 2 * ∑ z ∈ hurw, if onSite (Y + z) then 0 else u (Y + z)) x v := by
  have q : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
  have f : (4 : ℂ) = ((4 : ℝ) : ℂ) := by push_cast; rfl
  apply Complex.ext
  · rw [curvC_re, holeC_re]; simp only [holeC_re]; rw [hole_curv hc _ hx hv]; congr 1; funext Y
    rw [spread, q, f, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]; congr 2; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
  · rw [curvC_im, holeC_im]; simp only [holeC_im]; rw [hole_curv hc _ hx hv]; congr 1; funext Y
    rw [spread, q, f, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_sum]; congr 2; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp

theorem own_strainC (c : Fin 3 → ℝ) (u : V4 → ℂ) {Y : V4} (hY : isHole Y) (k : Fin 3) :
    strainC (holeC c u) Y k = c k * (16 * u Y + 2 * (∑ r ∈ ways, if cross r = k then u (Y + (r + r)) else 0) + 4 * ∑ z ∈ hurw, if onSite (Y + z) then 0 else u (Y + z)) := by
  have a : (16 : ℂ) = ((16 : ℝ) : ℂ) := by push_cast; rfl
  have b : (2 : ℂ) = ((2 : ℝ) : ℂ) := by push_cast; rfl
  have f : (4 : ℂ) = ((4 : ℝ) : ℂ) := by push_cast; rfl
  apply Complex.ext
  · rw [strainC_re]; simp only [holeC_re]
    rw [own_strain c _ hY, a, b, f, Complex.re_ofReal_mul, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum, Complex.re_sum]
    simp only [apply_ite Complex.re, Complex.zero_re]
  · rw [strainC_im]; simp only [holeC_im]
    rw [own_strain c _ hY, a, b, f, Complex.im_ofReal_mul, Complex.add_im, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul, Complex.im_sum, Complex.im_sum]
    simp only [apply_ite Complex.im, Complex.zero_im]

theorem even_ways : ∀ w ∈ ways, even4 w := by unfold even4; decide +kernel

theorem even_add {x y : V4} (hx : even4 x) (hy : even4 y) : even4 (x + y) := by simp only [even4, Pi.add_apply] at *; omega

theorem even_half {Y : V4} (h : onSite Y) : even4 (halved Y) := by simp only [onSite, even4, halved] at *; omega

theorem even_corner : ∀ p ∈ corners, even4 p.1 := fun p hp => even_ways _ (corners_ways p hp).1

/-- **The wave.** One number for each cross, and on the holes a wave with one number for each class. -/
def cellWave (K : Fin 4 → ℂ) (c : Fin 3 → ℝ) (B : Fin 3 → ℂ) (x v : V4) : ℂ := phase K (x + x) * holeC c (onHoles K B) 0 v

theorem onHoles_add {K : Fin 4 → ℂ} (B : Fin 3 → ℂ) {x : V4} (hx : even4 x) (Y : V4) : onHoles K B (x + x + Y) = phase K (x + x) * onHoles K B Y := by
  have a : (x + x + Y) 0 % 2 = Y 0 % 2 := by simp only [Pi.add_apply]; omega
  have b : ((x + x + Y) 0 + (x + x + Y) 1 + (x + x + Y) 2 + (x + x + Y) 3) % 4 = (Y 0 + Y 1 + Y 2 + Y 3) % 4 := by simp only [Pi.add_apply, even4] at *; omega
  have k : kind (x + x + Y) = kind Y := by rw [kind, kind, a, b]
  rw [onHoles, onHoles, k, phase_add]; simp only [onSite_add hx]
  split_ifs
  · rw [mul_zero]
  · ring

theorem cellWave_even {K : Fin 4 → ℂ} (c : Fin 3 → ℝ) (B : Fin 3 → ℂ) {x : V4} (hx : even4 x) (v : V4) : cellWave K c B x v = holeC c (onHoles K B) x v := by
  rw [cellWave, holeC, holeC, mul_left_comm, Finset.mul_sum]; congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs
  · rw [onHoles_add B hx, add_zero, zero_add]
  · rw [mul_zero]

theorem cellWave_isWave (K : Fin 4 → ℂ) (c : Fin 3 → ℝ) (B : Fin 3 → ℂ) : IsWave K (cellWave K c B) := fun x v => by
  rw [cellWave, cellWave, add_zero, phase_zero, one_mul]

theorem holeC_back (c : Fin 3 → ℝ) (u : V4 → ℂ) (x : V4) {v : V4} (hv : v ∈ ways) : holeC c u (x + v) (-v) = holeC c u x v :=
  Complex.ext (by rw [holeC_re, holeC_re, holeField_back c _ x hv]) (by rw [holeC_im, holeC_im, holeField_back c _ x hv])

theorem cellWave_back (K : Fin 4 → ℂ) (c : Fin 3 → ℝ) (B : Fin 3 → ℂ) : BothWays (cellWave K c B) := fun x v hv => by
  have a := holeC_back c (onHoles K B) 0 hv
  rw [zero_add, ← cellWave_even c B (even_ways v hv)] at a
  rw [wave_at (cellWave_isWave K c B) x v (-v), a, cellWave]

theorem curvC_congr {ψ φ : V4 → V4 → ℂ} (h : ∀ x, even4 x → ∀ v, ψ x v = φ x v) {x : V4} (hx : even4 x) (v : V4) : curvC ψ x v = curvC φ x v := by
  rw [curvC, curvC]; congr 2
  · exact Finset.sum_congr rfl fun w _ => by rw [h x hx]
  · exact Finset.sum_congr rfl fun p hp => by rw [h _ (even_add hx (even_corner p hp))]

theorem strainC_congr {ψ φ : V4 → V4 → ℂ} (h : ∀ x, even4 x → ∀ v, ψ x v = φ x v) (Y : V4) (k : Fin 3) : strainC ψ Y k = strainC φ Y k := by
  rw [strainC, strainC]; refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · exact Finset.sum_congr rfl fun z _ => by split_ifs with e; exacts [h _ (even_half e.2) w, rfl]
  · rfl

theorem drop_site (K : Fin 4 → ℂ) (B : Fin 3 → ℂ) (Y : V4) : (∑ z ∈ hurw, if onSite (Y + z) then 0 else onHoles K B (Y + z)) = ∑ z ∈ hurw, onHoles K B (Y + z) :=
  Finset.sum_congr rfl fun z _ => by split_ifs with e; exacts [by rw [onHoles, if_pos e], rfl]

/-- What is beside a way from 0 is a unit of Hurwitz; and these are holes. -/
theorem units_holes {z : V4} (hz : z ∈ hurw) : ∃ x, even4 x ∧ z = x + x + spine (kind z) :=
  hole_of ((by decide +kernel : ∀ z ∈ hurw, z 0 % 2 = z 1 % 2 ∧ z 1 % 2 = z 2 % 2 ∧ z 2 % 2 = z 3 % 2) z hz) ((by decide +kernel : ∀ z ∈ hurw, ¬ onSite z) z hz)

theorem spread_hole {K : Fin 4 → ℂ} {B : Fin 3 → ℂ} (hB : triple K *ᵥ B = 0) {x : V4} (hx : even4 x) (c : Fin 3) :
    4 * onHoles K B (x + x + spine c) + 1 / 2 * ∑ z ∈ hurw, onHoles K B (x + x + spine c + z) = 0 := by
  have := spread_wave K B c
  rw [hB, Pi.zero_apply, mul_zero] at this
  have s : ∑ z ∈ hurw, onHoles K B (x + x + spine c + z) = phase K (x + x) * ∑ z ∈ hurw, onHoles K B (spine c + z) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by rw [add_assoc, onHoles_add B hx]
  rw [s, onHoles_add B hx]; linear_combination phase K (x + x) * this

/-- **It is a wave of empty space** when its three numbers on the holes are in the kernel of the matrix of the mean phases. -/
theorem cellWave_vacuum {K : Fin 4 → ℂ} {c : Fin 3 → ℝ} (hc : c 0 + c 1 + c 2 = 0) {B : Fin 3 → ℂ} (hB : triple K *ᵥ B = 0) : Vacuum (cellWave K c B) := fun x v hv => by
  have z0 : even4 0 := by simp [even4]
  rw [curvC_wave (cellWave_isWave K c B), curvC_congr (fun x hx v => cellWave_even c B hx v) z0, hole_curvC hc _ z0 hv, holeC]
  rw [Finset.sum_eq_zero fun z hz => ?_, mul_zero, mul_zero]
  split_ifs
  · obtain ⟨y, hy, e⟩ := units_holes hz
    rw [add_zero, zero_add, drop_site, e]; exact spread_hole hB hy _
  · rfl

theorem cellWave_strain {K : Fin 4 → ℂ} (c : Fin 3 → ℝ) {B : Fin 3 → ℂ} (hB : triple K *ᵥ B = 0) (i k : Fin 3) : strainC (cellWave K c B) (spine i) k = -8 * c k * along K k * (B i * phase K (spine i)) := by
  have z0 : even4 0 := by simp [even4]
  have h : isHole (spine i) := ⟨0, z0, i, by simp⟩
  have o : onHoles K B (spine i) = B i * phase K (spine i) := by
    have := kind_spine z0 i; simp only [add_zero, zero_add] at this; rw [onHoles, if_neg this.2, this.1]
  have s := spread_hole hB z0 i
  simp only [add_zero, zero_add] at s
  have r : (∑ r ∈ ways, if cross r = k then onHoles K B (spine i + (r + r)) else 0) = (8 - 4 * along K k) * onHoles K B (spine i) := by
    have n : ∑ r ∈ ways, (if cross r = k then (1 : ℂ) else 0) = 8 := by
      rw [← Finset.sum_filter, Finset.sum_const, cross_counts]; norm_num
    rw [along, ← n, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r hr => ?_
    split_ifs
    · rw [add_comm, onHoles_add B (even_ways r hr)]; ring
    · ring
  rw [strainC_congr (fun x hx v => cellWave_even c B hx v), own_strainC c _ h, r, drop_site, ← o]
  linear_combination 8 * (c k : ℂ) * s

/-- **When there is a gravitational wave on the lattice.** Let the square of the wave number be other than 0 along some cross. Then there is a wave of empty space that strains a cell exactly if `K` lies on Cayley's cubic. -/
theorem wave_iff_cubic {K : Fin 4 → ℂ} (hK : ∃ k, along K k ≠ 0) : (∃ ψ, IsWave K ψ ∧ BothWays ψ ∧ Vacuum ψ ∧ Strained ψ) ↔ cayley (meanPhase K 0) (meanPhase K 1) (meanPhase K 2) = 0 := by
  constructor
  · rintro ⟨ψ, h, -, v, s⟩; exact cubic_of_wave h v s
  · intro h
    rw [← triple_det] at h
    obtain ⟨B, hB, z⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hB
    have hi : B i ≠ 0 := hi
    have go : ∀ (c : Fin 3 → ℝ) (k l : Fin 3), c 0 + c 1 + c 2 = 0 → (c k : ℂ) * along K k ≠ c l * along K l → ∃ ψ, IsWave K ψ ∧ BothWays ψ ∧ Vacuum ψ ∧ Strained ψ := fun c k l hc ne =>
      ⟨cellWave K c B, cellWave_isWave K c B, cellWave_back K c B, cellWave_vacuum hc z, spine i, ⟨0, by simp [even4], i, by simp⟩, k, l, fun e => ne (by
        rw [cellWave_strain c z, cellWave_strain c z] at e
        have f : B i * phase K (spine i) ≠ 0 := mul_ne_zero hi (phase_ne _ _)
        have := mul_right_cancel₀ f e; linear_combination (-1 / 8 : ℂ) * this)⟩
    by_contra no
    have a := fun k l => not_not.1 fun e => no (go ![1, -1, 0] k l (by simp) e)
    have b := fun k l => not_not.1 fun e => no (go ![0, 1, -1] k l (by simp) e)
    have a0 := a 0 2; have a1 := a 1 2; have b2 := b 2 0
    simp at a0 a1 b2
    obtain ⟨k, hk⟩ := hK
    fin_cases k
    · exact hk a0
    · exact hk a1
    · exact hk b2

end RH.WaysJoins
