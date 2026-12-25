import Vendor.Whole.Dec25.TwinObjects.TwistForm
import Vendor.Whole.Dec18.SethWilsonNotes.Seth.YMCentre.Twist.AxisPerm

/-!
# A flat twisted field exists exactly when the 't Hooft form is even, on every lattice `L⁴`

ym_gap's header of `TwistFano` calls odd `κ` "the sector of half-integer topological charge" and gives numerics; the torus side has
the twisted action `twistedAction n` of `SU(2)` on `(ℤ/L)⁴`, with no theorem on what `q n` does to it. Here the form decides
the zeros of the action.

* `eater_soft`: four elements of `SU(2)` with `A_μ A_ν = (−1)^{n_{μν}} A_ν A_μ` force `q n = 0`.
* `exists_eater`: for `q n = 0` such four elements exist, products of the two quaternion units `D`, `J` of
  `YMIRBasin.ConcreteHaar`.
* `eater_of_flat`: a field of zero twisted action on `(ℤ/L)⁴` gives four such elements, its holonomies round the four circles.
* **`flat_iff`**: for every `L ≥ 1`, `(∃ U, twistedAction n U = 0) ↔ q n = 0`.
* **`hard_floor`**: for `q n = 1` the twisted action is at least some `δ > 0` on every field.

**Used by name**: `act_plane`, `twistedAction`, `twBit`, `cs` and its rules, `rtr`, `rtr_cs_mul`, `plaquetteHolonomy`
(`Vendor/Whole/Dec18/SethWilsonNotes/Seth/YMCentre/Twist/`), `exists_explicit_form`, `abs_re_trace_le_two`, `dSU2`, `jSU2`
(`.../YMIRBasin/ConcreteHaarSU2.lean`).

**Beside it.** `intake/raw/plans_2026-12-18/seth_wilson_notes/ym_branch_a85548f47b/lean/src/YMCentre/Twist/` has the case of the
one-point torus (`hard_twist_exists_pos_floor`, and the floor `4/3` in `AllHardTwistsFloor`), on a module `SU2Realization` that is
not on disk. The proof here is another one, uses none of it, and holds for every `L`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.TwinObjects

open YMCentre.Twist YMCentre.Twist.ElectricRP StatementsV3 YMIRBasin.ConcreteHaar Finset

/-! ## Commuting up to the centre -/

/-- `X Y = (−1)^s Y X`. -/
def Rel (s : ZMod 2) (X Y : SUN 2) : Prop := X * Y = cs s * (Y * X)

theorem cs_mul_self (s : ZMod 2) : cs s * cs s = 1 := by
  rw [← cs_add, CharTwo.add_self_eq_zero, cs_zero]

theorem cs_inj {s t : ZMod 2} (h : cs s = cs t) : s = t := by
  have h1 := congrArg rtr h
  rw [← mul_one (cs s), ← mul_one (cs t), rtr_cs_mul, rtr_cs_mul] at h1
  have h2 : rtr 1 = 2 := by simp [rtr]
  rw [h2] at h1
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases t with rfl | rfl
  · rfl
  · exfalso; rw [ZMod.val_zero, val_one_two] at h1; norm_num at h1
  · exfalso; rw [ZMod.val_zero, val_one_two] at h1; norm_num at h1
  · rfl

theorem Rel.symm {s : ZMod 2} {X Y : SUN 2} (h : Rel s X Y) : Rel s Y X := by
  unfold Rel at h ⊢
  rw [h, ← mul_assoc, cs_mul_self, one_mul]

theorem Rel.mul {s t : ZMod 2} {X Y Z : SUN 2} (h : Rel s X Y) (h' : Rel t X Z) : Rel (s + t) X (Y * Z) := by
  unfold Rel at h h' ⊢
  calc X * (Y * Z) = X * Y * Z := (mul_assoc _ _ _).symm
    _ = cs s * (Y * (X * Z)) := by rw [h]; simp only [mul_assoc]
    _ = cs s * (Y * cs t * (Z * X)) := by rw [h']; simp only [mul_assoc]
    _ = cs (s + t) * (Y * Z * X) := by rw [← cs_comm t Y, cs_add]; simp only [mul_assoc]

theorem Rel.one (X : SUN 2) : Rel 0 X 1 := by
  unfold Rel; rw [cs_zero, mul_one, one_mul, one_mul]

theorem Rel.pow {s : ZMod 2} {X Y : SUN 2} (h : Rel s X Y) (a : ZMod 2) : Rel (a * s) X (Y ^ a.val) := by
  rcases zmod2_cases a with rfl | rfl
  · rw [zero_mul, ZMod.val_zero, pow_zero]; exact Rel.one X
  · rw [one_mul, val_one_two, pow_one]; exact h

theorem Rel.inv {s : ZMod 2} {X Y : SUN 2} (h : Rel s X Y) : Rel s X Y⁻¹ := by
  have h' := h.symm
  unfold Rel at h' ⊢
  have e : X = Y⁻¹ * (cs s * (X * Y)) := by rw [← h', inv_mul_cancel_left]
  calc X * Y⁻¹ = Y⁻¹ * (cs s * (X * Y)) * Y⁻¹ := by rw [← e]
    _ = Y⁻¹ * cs s * X := by simp only [mul_assoc, mul_inv_cancel, mul_one]
    _ = cs s * (Y⁻¹ * X) := by rw [← cs_comm, mul_assoc]

theorem Rel.unique {s t : ZMod 2} {X Y : SUN 2} (h : Rel s X Y) (h' : Rel t X Y) : s = t := by
  unfold Rel at h h'
  exact cs_inj (mul_right_cancel (h.symm.trans h'))

/-- The words `Xᵃ Yᵇ` of two anticommuting elements commute up to the symplectic form of their exponents. -/
theorem rel_word {X Y : SUN 2} (h : Rel 1 X Y) (a b c d : ZMod 2) :
    Rel (a * d + b * c) (X ^ a.val * Y ^ b.val) (X ^ c.val * Y ^ d.val) := by
  have hXX : Rel 0 X X := by unfold Rel; rw [cs_zero, one_mul]
  have hYY : Rel 0 Y Y := by unfold Rel; rw [cs_zero, one_mul]
  have h1 := ((hXX.pow c).mul (h.pow d)).symm.pow a
  have h2 := ((h.symm.pow c).mul (hYY.pow d)).symm.pow b
  have h3 := (h1.mul h2).symm
  convert h3 using 1
  ring

/-! ## What commutes with two non-commuting elements is central -/

theorem scalar_of_commute {A B C : Matrix (Fin 2) (Fin 2) ℂ} (hA : C * A = A * C) (hB : C * B = B * C)
    (hAB : A * B ≠ B * A) : C 0 0 - C 1 1 = 0 ∧ C 0 1 = 0 ∧ C 1 0 = 0 := by
  have ext2 : ∀ {M N : Matrix (Fin 2) (Fin 2) ℂ}, M = N → M 0 0 = N 0 0 ∧ M 0 1 = N 0 1 ∧ M 1 0 = N 1 0 := by
    rintro M N rfl; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨p1, p2, p3⟩ := ext2 hA
  obtain ⟨q1, q2, q3⟩ := ext2 hB
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at p1 p2 p3 q1 q2 q3
  have hm : ¬ (A 0 1 * B 1 0 - B 0 1 * A 1 0 = 0 ∧
      (A 0 0 - A 1 1) * B 0 1 - A 0 1 * (B 0 0 - B 1 1) = 0 ∧
      A 1 0 * (B 0 0 - B 1 1) - (A 0 0 - A 1 1) * B 1 0 = 0) := by
    rintro ⟨m1, m2, m3⟩
    apply hAB
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination m1
    · linear_combination m2
    · linear_combination m3
    · linear_combination -m1
  generalize ha0 : A 0 0 - A 1 1 = a0 at *
  generalize hb0 : B 0 0 - B 1 1 = b0 at *
  generalize hd : C 0 0 - C 1 1 = d at *
  generalize A 0 1 = a1 at *
  generalize A 1 0 = a2 at *
  generalize B 0 1 = b1 at *
  generalize B 1 0 = b2 at *
  generalize C 0 1 = x at *
  generalize C 1 0 = y at *
  have A1 : x * a2 - a1 * y = 0 := by linear_combination p1
  have A2 : d * a1 - x * a0 = 0 := by linear_combination p2 - a1 * hd + x * ha0
  have A3 : y * a0 - d * a2 = 0 := by linear_combination p3 - y * ha0 + a2 * hd
  have B1 : x * b2 - b1 * y = 0 := by linear_combination q1
  have B2 : d * b1 - x * b0 = 0 := by linear_combination q2 - b1 * hd + x * hb0
  have B3 : y * b0 - d * b2 = 0 := by linear_combination q3 - y * hb0 + b2 * hd
  have key : ∀ c : ℂ, c * (a1 * b2 - b1 * a2) = 0 → c * (a0 * b1 - a1 * b0) = 0 → c * (a2 * b0 - a0 * b2) = 0 → c = 0 := by
    intro c h1 h2 h3
    by_contra hc
    exact hm ⟨(mul_eq_zero.1 h1).resolve_left hc, (mul_eq_zero.1 h2).resolve_left hc, (mul_eq_zero.1 h3).resolve_left hc⟩
  refine ⟨key d ?_ ?_ ?_, key x ?_ ?_ ?_, key y ?_ ?_ ?_⟩
  · linear_combination -a1 * B3 - a2 * B2 - b0 * A1
  · linear_combination a0 * B2 - b0 * A2
  · linear_combination a0 * B3 - b0 * A3
  · linear_combination a1 * B1 - b1 * A1
  · linear_combination a1 * B2 - b1 * A2
  · linear_combination b0 * A1 + b2 * A2 + a1 * B3
  · linear_combination a2 * B1 - b2 * A1
  · linear_combination b1 * A3 + b0 * A1 + a2 * B2
  · linear_combination a2 * B3 - b2 * A3

theorem central_of_rel {A B C : SUN 2} (hA : Rel 0 C A) (hB : Rel 0 C B) (hAB : Rel 1 A B) (X : SUN 2) : Rel 0 C X := by
  have co : ∀ {X Y : SUN 2}, Rel 0 X Y → (X : Matrix (Fin 2) (Fin 2) ℂ) * Y = (Y : Matrix (Fin 2) (Fin 2) ℂ) * X := by
    intro X Y h
    unfold Rel at h
    rw [cs_zero, one_mul] at h
    simpa only [coe_mul_SUN] using congrArg (fun Z : SUN 2 => (Z : Matrix (Fin 2) (Fin 2) ℂ)) h
  have hne : (A : Matrix (Fin 2) (Fin 2) ℂ) * B ≠ (B : Matrix (Fin 2) (Fin 2) ℂ) * A := by
    intro h
    have h0 : Rel 0 A B := by
      unfold Rel; rw [cs_zero, one_mul]; exact Subtype.ext (by simpa only [coe_mul_SUN] using h)
    exact absurd (hAB.unique h0) (by decide)
  obtain ⟨c1, c2, c3⟩ := scalar_of_commute (co hA) (co hB) hne
  unfold Rel
  rw [cs_zero, one_mul]
  refine Subtype.ext ?_
  rw [coe_mul_SUN, coe_mul_SUN]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, c2, c3]
  · ring
  · linear_combination ((X : Matrix (Fin 2) (Fin 2) ℂ) 0 1) * c1
  · linear_combination -((X : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * c1
  · ring

/-! ## Four elements with the signs of a twist -/

/-- Four elements of `SU(2)` with `A_μ A_ν = (−1)^{n_{μν}} A_ν A_μ`: 't Hooft's twist eaters. -/
def IsEater (n : Tw) (A : Fin 4 → SUN 2) : Prop := ∀ μ ν : Fin 4, μ ≠ ν → Rel (n (plane μ ν)) (A μ) (A ν)

theorem eater_soft_aux {n : Tw} {A : Fin 4 → SUN 2} (h : IsEater n A) (h0 : n 0 = 1) : q n = 0 := by
  have h01 : Rel 1 (A 0) (A 1) := by have := h 0 1 (by decide); rwa [show plane 0 1 = 0 from rfl, h0] at this
  have h02 : Rel (n 1) (A 0) (A 2) := h 0 2 (by decide)
  have h03 : Rel (n 2) (A 0) (A 3) := h 0 3 (by decide)
  have h12 : Rel (n 3) (A 1) (A 2) := h 1 2 (by decide)
  have h13 : Rel (n 4) (A 1) (A 3) := h 1 3 (by decide)
  have h23 : Rel (n 5) (A 2) (A 3) := h 2 3 (by decide)
  -- the word in `A₀, A₁` with the signs `(s, t)` against `A₀, A₁`
  have word : ∀ s t : ZMod 2, Rel s (A 0) (A 0 ^ t.val * A 1 ^ s.val) ∧ Rel t (A 1) (A 0 ^ t.val * A 1 ^ s.val) := by
    intro s t
    have e0 := rel_word h01 1 0 t s
    have e1 := rel_word h01 0 1 t s
    rw [val_one_two, ZMod.val_zero, pow_one, pow_zero, mul_one, one_mul, zero_mul, add_zero] at e0
    rw [val_one_two, ZMod.val_zero, pow_one, pow_zero, one_mul, one_mul, zero_mul, zero_add] at e1
    exact ⟨e0, e1⟩
  -- an element with the signs of a word is that word times a central element
  have cen : ∀ (s t : ZMod 2) (Y : SUN 2), Rel s (A 0) Y → Rel t (A 1) Y →
      ∃ C : SUN 2, (∀ X, Rel 0 C X) ∧ Y = C * (A 0 ^ t.val * A 1 ^ s.val) := by
    intro s t Y hs ht
    obtain ⟨w0, w1⟩ := word s t
    refine ⟨Y * (A 0 ^ t.val * A 1 ^ s.val)⁻¹, ?_, by rw [inv_mul_cancel_right]⟩
    have r0 := (hs.mul w0.inv).symm
    have r1 := (ht.mul w1.inv).symm
    rw [CharTwo.add_self_eq_zero] at r0 r1
    exact central_of_rel r0 r1 h01
  obtain ⟨C, hC, eC⟩ := cen _ _ _ h02 h12
  obtain ⟨D, hD, eD⟩ := cen _ _ _ h03 h13
  have hw := rel_word h01 (n 3) (n 1) (n 4) (n 2)
  have r1 := ((hC _).symm.mul hw.symm).symm
  rw [← eC, zero_add] at r1
  have r2 := ((hD (A 2)).symm.mul r1)
  rw [← eD, zero_add] at r2
  have h5 := h23.unique r2
  unfold q
  rw [h0, h5]
  have e : 1 * (n 3 * n 2 + n 1 * n 4) + n 1 * n 4 + n 2 * n 3 = (n 1 * n 4 + n 2 * n 3) + (n 1 * n 4 + n 2 * n 3) := by ring
  rw [e, CharTwo.add_self_eq_zero]

theorem exists_perm : ∀ p : Fin 6, ∃ σ : Equiv.Perm (Fin 4), σ 0 = (ends p).1 ∧ σ 1 = (ends p).2 := by decide +kernel

/-- **Four elements of `SU(2)` that commute up to the signs of `n` force `q n = 0`.** -/
theorem eater_soft {n : Tw} {A : Fin 4 → SUN 2} (h : IsEater n A) : q n = 0 := by
  by_cases hn : ∃ p, n p = 1
  · obtain ⟨p, hp⟩ := hn
    obtain ⟨σ, h1, h2⟩ := exists_perm p
    rw [← q_act σ n]
    refine eater_soft_aux (A := A ∘ σ) (fun μ ν hμν => ?_) ?_
    · rw [act_plane σ n hμν]; exact h _ _ (σ.injective.ne hμν)
    · show n (plane (σ 0) (σ 1)) = 1
      rw [h1, h2, plane_ends, hp]
  · have : n = 0 := funext fun p => (zmod2_cases (n p)).resolve_right fun h => hn ⟨p, h⟩
    rw [this]; decide

set_option synthInstance.maxSize 1024 in
/-- A soft class is a symplectic Gram matrix of four vectors of the plane `𝔽₂²`. -/
theorem soft_gram : ∀ n : Tw, q n = 0 → ∃ x y : Fin 4 → ZMod 2, ∀ μ ν : Fin 4, μ ≠ ν →
    x μ * y ν + y μ * x ν = n (plane μ ν) := by
  decide +kernel

theorem rel_dj : Rel 1 dSU2 jSU2 := by
  unfold Rel
  rw [cs_one]
  refine Subtype.ext ?_
  rw [coe_negOne_mul, coe_mul_SUN, coe_mul_SUN]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dSU2, jSU2, Matrix.mul_apply, Fin.sum_univ_two]

/-- **Every soft class has its four elements**, products of `D` and `J`. -/
theorem exists_eater {n : Tw} (h : q n = 0) : ∃ A, IsEater n A := by
  obtain ⟨x, y, hxy⟩ := soft_gram n h
  refine ⟨fun μ => dSU2 ^ (x μ).val * jSU2 ^ (y μ).val, fun μ ν hμν => ?_⟩
  rw [← hxy μ ν hμν]
  exact rel_word rel_dj _ _ _ _

/-! ## Fields of zero twisted action -/

theorem rtr_one : rtr 1 = 2 := by simp [rtr]

theorem eq_one_of_rtr {P : SUN 2} (h : rtr P = 2) : P = 1 := by
  obtain ⟨a, b, hP, hn⟩ := exists_explicit_form P
  have h1 : a.re = 1 := by
    rw [rtr, hP] at h
    simp [Matrix.trace_fin_two] at h
    linarith
  rw [Complex.normSq_apply, Complex.normSq_apply, h1] at hn
  have h2 : a.im = 0 := by nlinarith [mul_self_nonneg a.im, mul_self_nonneg b.re, mul_self_nonneg b.im]
  have h3 : b.re = 0 := by nlinarith [mul_self_nonneg a.im, mul_self_nonneg b.re, mul_self_nonneg b.im]
  have h4 : b.im = 0 := by nlinarith [mul_self_nonneg a.im, mul_self_nonneg b.re, mul_self_nonneg b.im]
  have ha : a = 1 := Complex.ext h1 h2
  have hb : b = 0 := Complex.ext h3 h4
  refine Subtype.ext ?_
  rw [hP, ha, hb]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

theorem term_nonneg (s : ZMod 2) (P : SUN 2) : 0 ≤ 1 - (-1 : ℝ) ^ s.val * (rtr P / 2) := by
  have h := abs_le.1 (abs_re_trace_le_two P)
  change -2 ≤ rtr P ∧ rtr P ≤ 2 at h
  rcases zmod2_cases s with rfl | rfl
  · rw [ZMod.val_zero]; linarith [h.2]
  · rw [val_one_two]; linarith [h.1]

theorem term_eq_zero {s : ZMod 2} {P : SUN 2} (h : 1 - (-1 : ℝ) ^ s.val * (rtr P / 2) = 0) : P = cs s := by
  have h1 : cs s * P = 1 := eq_one_of_rtr (by rw [rtr_cs_mul]; linarith)
  calc P = cs s * (cs s * P) := by rw [← mul_assoc, cs_mul_self, one_mul]
    _ = cs s := by rw [h1, mul_one]

variable {L : ℕ} [NeZero L]

theorem twistedAction_nonneg (n : Tw) (U : LatticeConfig 2 L) : 0 ≤ twistedAction n U :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => term_nonneg _ _

/-- A field of zero twisted action has every plaquette equal to its centre sign. -/
theorem plaq_of_flat {n : Tw} {U : LatticeConfig 2 L} (h : twistedAction n U = 0) (x : LatticeSite L) {μ ν : Fin 4}
    (hμν : μ < ν) : plaquetteHolonomy U x μ ν = cs (twBit n x μ ν) := by
  have h1 := (sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => term_nonneg _ _).1 h x
    (mem_univ _)
  have h2 := (sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => term_nonneg _ _).1 h1 μ (mem_univ _)
  exact term_eq_zero ((sum_eq_zero_iff_of_nonneg fun _ _ => term_nonneg _ _).1 h2 ν (by simp [hμν]))

omit [NeZero L] in
theorem latticeShift_comm (x : LatticeSite L) (μ ν : Fin 4) :
    latticeShift (latticeShift x μ) ν = latticeShift (latticeShift x ν) μ := by
  simp only [latticeShift]; abel

/-- The holonomy along `k` links in the direction `μ`. -/
def line (U : LatticeConfig 2 L) (μ : Fin 4) : ℕ → LatticeSite L → SUN 2
  | 0, _ => 1
  | k + 1, x => U x μ * line U μ k (latticeShift x μ)

/-- `k` steps in the direction `μ`. -/
def steps (μ : Fin 4) (k : ℕ) (x : LatticeSite L) : LatticeSite L := (fun y => latticeShift y μ)^[k] x

omit [NeZero L] in
theorem steps_succ (μ : Fin 4) (k : ℕ) (x : LatticeSite L) : steps μ (k + 1) x = steps μ k (latticeShift x μ) := rfl

omit [NeZero L] in
theorem steps_eq (μ : Fin 4) (k : ℕ) (x : LatticeSite L) : steps μ k x = x + Pi.single μ (k : ZMod L) := by
  induction k generalizing x with
  | zero => simp [steps]
  | succ k ih =>
    rw [steps_succ, ih, latticeShift, add_assoc, ← Pi.single_add]
    congr 2
    push_cast; ring

omit [NeZero L] in
theorem steps_period (μ : Fin 4) (x : LatticeSite L) : steps μ L x = x := by
  rw [steps_eq, ZMod.natCast_self, Pi.single_zero, add_zero]

omit [NeZero L] in
/-- Moving one link of direction `ν` across a line of direction `μ` collects the signs of the plaquettes between. -/
theorem line_link {U : LatticeConfig 2 L} {b : LatticeSite L → ZMod 2} {μ ν : Fin 4}
    (hb : ∀ x, plaquetteHolonomy U x μ ν = cs (b x)) (k : ℕ) (x : LatticeSite L) :
    line U μ k x * U (steps μ k x) ν =
      cs (∑ i ∈ range k, b (steps μ i x)) * (U x ν * line U μ k (latticeShift x ν)) := by
  induction k generalizing x with
  | zero => simp [line, steps, cs_zero]
  | succ k ih =>
    have h1 : U x μ * U (latticeShift x μ) ν = cs (b x) * (U x ν * U (latticeShift x ν) μ) := by
      have h := hb x
      unfold plaquetteHolonomy at h
      rw [← h]; group
    calc line U μ (k + 1) x * U (steps μ (k + 1) x) ν
        = U x μ * (line U μ k (latticeShift x μ) * U (steps μ k (latticeShift x μ)) ν) := by
          rw [steps_succ, line, mul_assoc]
      _ = cs (∑ i ∈ range k, b (steps μ i (latticeShift x μ))) *
            (U x μ * U (latticeShift x μ) ν * line U μ k (latticeShift (latticeShift x μ) ν)) := by
          rw [ih, ← mul_assoc, ← cs_comm]; simp only [mul_assoc]
      _ = _ := by
          rw [h1, sum_range_succ', cs_add, line, latticeShift_comm x μ ν]
          simp only [mul_assoc, steps_succ]
          rfl

omit [NeZero L] in
/-- Moving a closed line of direction `μ` along a line of direction `ν`. -/
theorem line_line {U : LatticeConfig 2 L} {S : LatticeSite L → ZMod 2} {μ ν : Fin 4}
    (hS : ∀ x, line U μ L x * U x ν = cs (S x) * (U x ν * line U μ L (latticeShift x ν))) (j : ℕ) (x : LatticeSite L) :
    line U μ L x * line U ν j x = cs (∑ i ∈ range j, S (steps ν i x)) * (line U ν j x * line U μ L (steps ν j x)) := by
  induction j generalizing x with
  | zero => simp [line, steps, cs_zero]
  | succ j ih =>
    calc line U μ L x * line U ν (j + 1) x
        = line U μ L x * U x ν * line U ν j (latticeShift x ν) := by rw [line, mul_assoc]
      _ = cs (S x) * (U x ν * (line U μ L (latticeShift x ν) * line U ν j (latticeShift x ν))) := by
          rw [hS]; simp only [mul_assoc]
      _ = _ := by
          rw [ih, ← mul_assoc (U x ν), ← cs_comm _ (U x ν), sum_range_succ', cs_add, cs_comm (∑ i ∈ range j, _) (cs _), line]
          simp only [mul_assoc, steps_succ]
          rfl

/-- The signs over the whole plane through `0` add to the twist of the plane. -/
theorem sum_twBit (n : Tw) {μ ν : Fin 4} (h : μ ≠ ν) :
    ∑ j ∈ range L, ∑ i ∈ range L, twBit n (steps μ i (steps ν j (0 : LatticeSite L))) μ ν = n (plane μ ν) := by
  have hL : 0 < L := NeZero.pos L
  have cast0 : ∀ i ∈ range L, ((i : ZMod L) = 0 ↔ i = 0) := fun i hi => by
    rw [ZMod.natCast_eq_zero_iff]
    exact ⟨fun hd => Nat.eq_zero_of_dvd_of_lt hd (mem_range.1 hi), fun h0 => h0 ▸ dvd_zero _⟩
  have e : ∀ j ∈ range L, ∀ i ∈ range L, twBit n (steps μ i (steps ν j (0 : LatticeSite L))) μ ν =
      if j = 0 ∧ i = 0 then n (plane μ ν) else 0 := by
    intro j hj i hi
    have h1 : steps μ i (steps ν j (0 : LatticeSite L)) μ = (i : ZMod L) := by simp [steps_eq, h]
    have h2 : steps μ i (steps ν j (0 : LatticeSite L)) ν = (j : ZMod L) := by simp [steps_eq, h.symm]
    rw [twBit, h1, h2]
    exact if_congr (by rw [cast0 i hi, cast0 j hj, and_comm]) rfl rfl
  rw [sum_congr rfl fun j hj => sum_congr rfl fun i hi => e j hj i hi,
    sum_eq_single_of_mem 0 (mem_range.2 hL) (fun j _ hj => sum_eq_zero fun i _ => by simp [hj]),
    sum_eq_single_of_mem 0 (mem_range.2 hL) (fun i _ hi => by simp [hi])]
  simp

/-- **The holonomies of a flat twisted field round the four circles commute up to the signs of the twist.** -/
theorem eater_of_flat {n : Tw} {U : LatticeConfig 2 L} (h : twistedAction n U = 0) :
    IsEater n fun μ => line U μ L 0 := by
  have main : ∀ μ ν : Fin 4, μ < ν → Rel (n (plane μ ν)) (line U μ L 0) (line U ν L 0) := by
    intro μ ν hμν
    have h1 : ∀ x, line U μ L x * U x ν =
        cs (∑ i ∈ range L, twBit n (steps μ i x) μ ν) * (U x ν * line U μ L (latticeShift x ν)) := fun x => by
      have := line_link (fun y => plaq_of_flat h y hμν) L x
      rwa [steps_period] at this
    have h2 := line_line h1 L 0
    rw [steps_period, sum_twBit n hμν.ne] at h2
    exact h2
  intro μ ν hμν
  rcases lt_or_gt_of_ne hμν with hlt | hlt
  · exact main μ ν hlt
  · rw [plane_comm]; exact (main ν μ hlt).symm

/-- The field with `A_μ` on the links that leave the wall `x_μ = 0` and `1` on every other link. -/
def wallField (A : Fin 4 → SUN 2) : LatticeConfig 2 L := fun x μ => if x μ = 0 then A μ else 1

theorem wallField_flat {n : Tw} {A : Fin 4 → SUN 2} (hA : IsEater n A) : twistedAction n (wallField (L := L) A) = 0 := by
  refine sum_eq_zero fun x _ => sum_eq_zero fun μ _ => sum_eq_zero fun ν hν => ?_
  have hμν : μ ≠ ν := (mem_filter.1 hν).2.ne
  have h1 : latticeShift x μ ν = x ν := by simp [latticeShift, hμν.symm]
  have h2 : latticeShift x ν μ = x μ := by simp [latticeShift, hμν]
  have hp : plaquetteHolonomy (wallField (L := L) A) x μ ν = cs (twBit n x μ ν) := by
    unfold plaquetteHolonomy wallField twBit
    rw [h1, h2]
    by_cases a : x μ = 0 <;> by_cases b : x ν = 0
    · have := hA μ ν hμν
      unfold Rel at this
      simp only [a, b, and_self, if_true]
      rw [this]; group
    all_goals simp [a, b, cs_zero]
  have hs : ((-1 : ℝ) ^ (twBit n x μ ν).val) * (-1 : ℝ) ^ (twBit n x μ ν).val = 1 := by
    rcases zmod2_cases (twBit n x μ ν) with e | e <;> rw [e]
    · rw [ZMod.val_zero]; norm_num
    · rw [val_one_two]; norm_num
  have hr : rtr (plaquetteHolonomy (wallField (L := L) A) x μ ν) = (-1 : ℝ) ^ (twBit n x μ ν).val * 2 := by
    rw [hp, ← mul_one (cs _), rtr_cs_mul, rtr_one]
  rw [hr]
  linear_combination -hs

/-- **On every lattice `(ℤ/L)⁴` the twist `n` has a field of zero `SU(2)` action exactly when `q n = 0`.** -/
theorem flat_iff (L : ℕ) [NeZero L] (n : Tw) : (∃ U : LatticeConfig 2 L, twistedAction n U = 0) ↔ q n = 0 :=
  ⟨fun ⟨_, hU⟩ => eater_soft (eater_of_flat hU), fun h => let ⟨A, hA⟩ := exists_eater h; ⟨wallField A, wallField_flat hA⟩⟩

/-- **A hard twist costs action**: for `q n = 1` the twisted action has a positive floor over all fields. -/
theorem hard_floor (L : ℕ) [NeZero L] {n : Tw} (h : q n = 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ U : LatticeConfig 2 L, δ ≤ twistedAction n U := by
  obtain ⟨U₀, -, hmin⟩ := isCompact_univ.exists_isMinOn (s := (Set.univ : Set (LatticeConfig 2 L)))
    ⟨fun _ _ => 1, Set.mem_univ _⟩ (continuous_twistedAction (L := L) n).continuousOn
  refine ⟨twistedAction n U₀, lt_of_le_of_ne (twistedAction_nonneg n U₀) fun h0 => ?_, fun U => hmin (Set.mem_univ U)⟩
  have := (flat_iff L n).1 ⟨U₀, h0.symm⟩
  rw [h] at this
  exact absurd this (by decide)

end RH.TwinObjects

#print axioms RH.TwinObjects.eater_soft
#print axioms RH.TwinObjects.exists_eater
#print axioms RH.TwinObjects.eater_of_flat
#print axioms RH.TwinObjects.flat_iff
#print axioms RH.TwinObjects.hard_floor
