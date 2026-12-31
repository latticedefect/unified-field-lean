import Vendor.Whole.Dec30.WaysJoins.WaveTable
import Vendor.Whole.Dec30.WaysJoins.OneNumber

/-!
# The identity behind the load, by one number

Tom, 2026-12-31: "Prove a long wave loads the lattice by its energy, as light does; position conditions later".

* `mono`, `phaseV`: the change of the square of an edge, and the phases of a wave and its mirror on two edges, as linear forms with whole coefficients.
* `leftT`, `rightT`: the two sides, Regge's and Einstein's, as sums of products of four linear forms.
* **`at_one`**: at the powers of `2⁴⁴` the two sides add up to 0. The kernel works out one whole number of about a million bits. **`form_zero`**: so they add up to 0 everywhere, over every commutative ring (`Quad.zero`).

Fifth of the seven files of `LongWaveLoad.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Matrix
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Coordinates -/

section
variable {R : Type*} [CommRing R]

/-- The place of the entry `(a, b)` of a symmetric table among its ten numbers. -/
def ix (a b : Fin 4) : Fin 10 := ![![0, 1, 2, 3], ![1, 4, 5, 6], ![2, 5, 7, 8], ![3, 6, 8, 9]] a b

/-- The ten numbers of a symmetric table. -/
def ten (h : Fin 4 → Fin 4 → R) : Fin 10 → R := ![h 0 0, h 0 1, h 0 2, h 0 3, h 1 1, h 1 2, h 1 3, h 2 2, h 2 3, h 3 3]

theorem ten_ix {h : Fin 4 → Fin 4 → R} (s : ∀ a b, h a b = h b a) (a b : Fin 4) : ten h (ix a b) = h a b := by
  fin_cases a <;> fin_cases b <;> simp [ten, ix] <;> exact s _ _

/-- `1`, the four numbers of a wave vector, and its ten products, at places where a sum of two places is never a sum of two others: `κ` at the places 1, 4, 9, 11, and nothing at the eight places left over. The three orders in `κ` have weights `α`, `β`, `γ` of their own. -/
def places (α β γ : R) (κ : Fin 4 → R) : Fin 23 → R := ![α, β * κ 0, γ * (κ 0 * κ 0), 0, β * κ 1, γ * (κ 0 * κ 1), 0, 0, γ * (κ 1 * κ 1), β * κ 2, γ * (κ 0 * κ 2), β * κ 3, γ * (κ 0 * κ 3), γ * (κ 1 * κ 2), 0, γ * (κ 1 * κ 3), 0, 0, γ * (κ 2 * κ 2), 0, γ * (κ 2 * κ 3), 0, γ * (κ 3 * κ 3)]

/-- The place of a product. -/
def jx (a b : Fin 4) : Fin 23 := ![![2, 5, 10, 12], ![5, 8, 13, 15], ![10, 13, 18, 20], ![12, 15, 20, 22]] a b

theorem places_jx (α β γ : R) (κ : Fin 4 → R) (a b : Fin 4) : places α β γ κ (jx a b) = γ * (κ a * κ b) := by
  fin_cases a <;> fin_cases b <;> simp [places, jx] <;> ring

/-- One coordinate alone. -/
def unit {n : ℕ} (i j : Fin n) : ℤ := if j = i then 1 else 0

theorem dot_unit {n : ℕ} (i : Fin n) (x : Fin n → R) : dot (unit i) x = x i := by
  rw [dot_eq, Finset.sum_eq_single i]
  · simp [unit]
  · intro j _ h; simp [unit, h]
  · simp

/-- `v · h · v` as a linear form in `h`. -/
def mono (v : V4) : Fin 10 → ℤ := ![v 0 * v 0, 2 * (v 0 * v 1), 2 * (v 0 * v 2), 2 * (v 0 * v 3), v 1 * v 1, 2 * (v 1 * v 2), 2 * (v 1 * v 3), v 2 * v 2, 2 * (v 2 * v 3), v 3 * v 3]

/-- `v · h · v`. -/
def len2 (h : Fin 4 → Fin 4 → R) (v : V4) : R := ∑ a, ∑ b, (v a : R) * h a b * v b

theorem dot_mono {h : Fin 4 → Fin 4 → R} (s : ∀ a b, h a b = h b a) (v : V4) : dot (mono v) (ten h) = len2 h v := by
  rw [dot_eq, len2]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, mono, ten]; simp
  rw [s 1 0, s 2 0, s 3 0, s 2 1, s 3 1, s 3 2]; ring

/-- `κ · v`. -/
def climb (κ : Fin 4 → R) (v : V4) : R := ∑ a, κ a * v a

/-- 12 times what the phases of two waves, one along `κ` on the edge from `p` to `q` and one against it on the edge from `r` to `s`, give to the second order in `κ`; as a function of the four phases, the three orders with weights of their own. -/
def fourPhases (α β γ : R) (p q r s : R) : R := α * 12 + β * (6 * (p + q - r - s)) + γ * (2 * (p * p + p * q + q * q) + 2 * (r * r + r * s + s * s) - 3 * ((p + q) * (r + s)))

/-- The coefficients of a product of two coordinates in it. -/
def twoV (p q r s : V4) (a b : Fin 4) : ℤ := 2 * (p a * p b + q a * q b + r a * r b + s a * s b) + (p a * q b + p b * q a + r a * s b + r b * s a) - 3 * ((p a + q a) * (r b + s b))

/-- The same as a linear form in `places κ`. -/
def phaseV (p q r s : V4) : Fin 23 → ℤ :=
  ![12, 6 * (p 0 + q 0 - r 0 - s 0), twoV p q r s 0 0, 0, 6 * (p 1 + q 1 - r 1 - s 1), twoV p q r s 0 1 + twoV p q r s 1 0, 0, 0, twoV p q r s 1 1, 6 * (p 2 + q 2 - r 2 - s 2), twoV p q r s 0 2 + twoV p q r s 2 0,
    6 * (p 3 + q 3 - r 3 - s 3), twoV p q r s 0 3 + twoV p q r s 3 0, twoV p q r s 1 2 + twoV p q r s 2 1, 0, twoV p q r s 1 3 + twoV p q r s 3 1, 0, 0, twoV p q r s 2 2, 0, twoV p q r s 2 3 + twoV p q r s 3 2, 0, twoV p q r s 3 3]

theorem dot_phase (α β γ : R) (κ : Fin 4 → R) (p q r s : V4) : dot (phaseV p q r s) (places α β γ κ) = fourPhases α β γ (climb κ p) (climb κ q) (climb κ r) (climb κ s) := by
  rw [dot_eq]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, phaseV, places, climb, twoV, fourPhases]; simp; ring
end

theorem two_le {p q r s : V4} (hp : ∀ a, |p a| ≤ 2) (hq : ∀ a, |q a| ≤ 2) (hr : ∀ a, |r a| ≤ 2) (hs : ∀ a, |s a| ≤ 2) (a b : Fin 4) : (twoV p q r s a b).natAbs ≤ 96 := by
  have h : ∀ x y : ℤ, |x| ≤ 2 → |y| ≤ 2 → -4 ≤ x * y ∧ x * y ≤ 4 := fun x y hx hy => by
    have : |x * y| ≤ 4 := by rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y]
    exact abs_le.1 this
  have h1 := h _ _ (hp a) (hp b); have h2 := h _ _ (hq a) (hq b); have h3 := h _ _ (hr a) (hr b); have h4 := h _ _ (hs a) (hs b)
  have h5 := h _ _ (hp a) (hq b); have h6 := h _ _ (hp b) (hq a); have h7 := h _ _ (hr a) (hs b); have h8 := h _ _ (hr b) (hs a)
  have h9 := h _ _ (hp a) (hr b); have k1 := h _ _ (hp a) (hs b); have k2 := h _ _ (hq a) (hr b); have k3 := h _ _ (hq a) (hs b)
  have k : |twoV p q r s a b| ≤ 96 := by rw [abs_le, twoV]; constructor <;> linarith
  rw [Int.abs_eq_natAbs] at k; exact_mod_cast k

theorem phase_size {p q r s : V4} (hp : ∀ a, |p a| ≤ 2) (hq : ∀ a, |q a| ≤ 2) (hr : ∀ a, |r a| ≤ 2) (hs : ∀ a, |s a| ≤ 2) : size (phaseV p q r s) ≤ 1740 := by
  have t := two_le hp hq hr hs
  have l : ∀ a, (6 * (p a + q a - r a - s a)).natAbs ≤ 48 := fun a => by have h1 := abs_le.1 (hp a); have h2 := abs_le.1 (hq a); have h3 := abs_le.1 (hr a); have h4 := abs_le.1 (hs a); omega
  have d : ∀ a b, (twoV p q r s a b + twoV p q r s b a).natAbs ≤ 192 := fun a b => (Int.natAbs_add_le _ _).trans (add_le_add (t a b) (t b a))
  rw [size, ← List.ofFn_eq_map, List.sum_ofFn]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, phaseV]; simp
  have := l 0; have := l 1; have := l 2; have := l 3; have := t 0 0; have := t 1 1; have := t 2 2; have := t 3 3; have := d 0 1; have := d 0 2; have := d 0 3; have := d 1 2; have := d 1 3; have := d 2 3
  omega

/-! ## 2. The two sides -/

/-- The left side: the 24 simplices of a site, for each its ten edges, and for each of these every two edges. -/
def leftT : Quad 10 10 10 23 := (List.finRange 3).flatMap fun c => (List.finRange 2).flatMap fun s₁ => (List.finRange 2).flatMap fun s₂ => (List.finRange 2).flatMap fun s₃ => (List.finRange 10).map fun e =>
  (mono (vert c s₁ s₂ s₃ (pr e).2 - vert c s₁ s₂ s₃ (pr e).1), (List.finRange 10).map fun x =>
    (mono (vert c s₁ s₂ s₃ (pr x).2 - vert c s₁ s₂ s₃ (pr x).1), (List.finRange 10).map fun y =>
      (bothT e x y, mono (vert c s₁ s₂ s₃ (pr y).2 - vert c s₁ s₂ s₃ (pr y).1), phaseV (vert c s₁ s₂ s₃ (pr x).1) (vert c s₁ s₂ s₃ (pr x).2) (vert c s₁ s₂ s₃ (pr y).1) (vert c s₁ s₂ s₃ (pr y).2))))

/-- The right side: `2304 H_ab τ_ab`, term by term. -/
def rightT : Quad 10 10 10 23 := ((List.finRange 4).flatMap fun a => (List.finRange 4).map fun b => (unit (ix a b), (List.finRange 4).flatMap fun c => (List.finRange 4).flatMap fun d => [
    (unit (ix a c), [(-2304, unit (ix b d), unit (jx c d)), (2304, unit (ix c b), unit (jx d d))]),
    (unit (ix a c), [(-2304, unit (ix c d), unit (jx b d))]),
    (unit (ix c d), [(-2304, unit (ix a c), unit (jx b d)), (1152, unit (ix c d), unit (jx a b)), (1152, unit (ix a b), unit (jx c d))]),
    (unit (ix a b), [(1152, unit (ix c d), unit (jx c d)), (-1152, unit (ix c c), unit (jx d d))]),
    (unit (ix c c), [(2304, unit (ix a d), unit (jx d b)), (-1152, unit (ix d d), unit (jx a b)), (-1152, unit (ix a b), unit (jx d d))]),
    (unit (ix a c), [(2304, unit (ix d d), unit (jx c b))])]))
  ++ (List.finRange 4).map fun a => (unit (ix a a), (List.finRange 4).flatMap fun c => (List.finRange 4).flatMap fun d => (List.finRange 4).flatMap fun e => [
    (unit (ix c e), [(1152, unit (ix c d), unit (jx e d))]),
    (unit (ix c d), [(-576, unit (ix c d), unit (jx e e)), (-576, unit (ix e e), unit (jx c d))]),
    (unit (ix e e), [(-576, unit (ix c d), unit (jx c d))]),
    (unit (ix d d), [(576, unit (ix e e), unit (jx c c))])])

/-! ## 3. Both at one point -/

/-- The number at which the forms are tried. -/
def beta : ℕ := 2 ^ 44

/-- A fourPhases at that point. -/
def alongZ (v : V4) : ℤ := out (v 0 * place beta 1 (1 : Fin 23) + v 1 * place beta 1 (4 : Fin 23) + v 2 * place beta 1 (9 : Fin 23) + v 3 * place beta 1 (11 : Fin 23))

/-- `fourPhases` for the kernel. -/
def phasesZ (p q r s : ℤ) : ℤ := 12 + 6 * (p + q - r - s) + (2 * (p * p + p * q + q * q) + 2 * (r * r + r * s + s * s) - 3 * ((p + q) * (r + s)))

/-- The left side at that point, in numbers. -/
def leftN : Nest := (List.finRange 3).flatMap fun c => (List.finRange 2).flatMap fun s₁ => (List.finRange 2).flatMap fun s₂ => (List.finRange 2).flatMap fun s₃ => (List.finRange 10).map fun e =>
  (dotZ (mono (vert c s₁ s₂ s₃ (pr e).2 - vert c s₁ s₂ s₃ (pr e).1)) (place beta (10 * (10 * 23))), (List.finRange 10).map fun x =>
    (dotZ (mono (vert c s₁ s₂ s₃ (pr x).2 - vert c s₁ s₂ s₃ (pr x).1)) (place beta (10 * 23)), (List.finRange 10).map fun y =>
      out (bothT e x y * out (dotZ (mono (vert c s₁ s₂ s₃ (pr y).2 - vert c s₁ s₂ s₃ (pr y).1)) (place beta 23)
        * out (phasesZ (alongZ (vert c s₁ s₂ s₃ (pr x).1)) (alongZ (vert c s₁ s₂ s₃ (pr x).2)) (alongZ (vert c s₁ s₂ s₃ (pr y).1)) (alongZ (vert c s₁ s₂ s₃ (pr y).2)))))))

/-- The right side at that point. -/
def rightN : Nest :=
  let H := fun a b => place beta (10 * (10 * 23)) (ix a b)
  let F := fun a b => place beta (10 * 23) (ix a b)
  let G := fun w a b c d => out (w * out (place beta 23 (ix a b) * place beta 1 (jx c d)))
  ((List.finRange 4).flatMap fun a => (List.finRange 4).map fun b => (H a b, (List.finRange 4).flatMap fun c => (List.finRange 4).flatMap fun d => [
    (F a c, [G (-2304) b d c d, G 2304 c b d d]),
    (F a c, [G (-2304) c d b d]),
    (F c d, [G (-2304) a c b d, G 1152 c d a b, G 1152 a b c d]),
    (F a b, [G 1152 c d c d, G (-1152) c c d d]),
    (F c c, [G 2304 a d d b, G (-1152) d d a b, G (-1152) a b d d]),
    (F a c, [G 2304 d d c b])]))
  ++ (List.finRange 4).map fun a => (H a a, (List.finRange 4).flatMap fun c => (List.finRange 4).flatMap fun d => (List.finRange 4).flatMap fun e => [
    (F c e, [G 1152 c d e d]),
    (F c d, [G (-576) c d e e, G (-576) e e c d]),
    (F e e, [G (-576) c d c d]),
    (F d d, [G 576 e e c c])])

/-- **The two sides are the same number.** -/
theorem at_one : Nest.val (leftN ++ rightN) = 0 := by decide +kernel

theorem dot_phase_place (β : ℕ) (p q r s : V4) : dot (phaseV p q r s) (place β 1) = phasesZ (out (p 0 * place β 1 (1 : Fin 23) + p 1 * place β 1 (4 : Fin 23) + p 2 * place β 1 (9 : Fin 23) + p 3 * place β 1 (11 : Fin 23)))
    (out (q 0 * place β 1 (1 : Fin 23) + q 1 * place β 1 (4 : Fin 23) + q 2 * place β 1 (9 : Fin 23) + q 3 * place β 1 (11 : Fin 23)))
    (out (r 0 * place β 1 (1 : Fin 23) + r 1 * place β 1 (4 : Fin 23) + r 2 * place β 1 (9 : Fin 23) + r 3 * place β 1 (11 : Fin 23)))
    (out (s 0 * place β 1 (1 : Fin 23) + s 1 * place β 1 (4 : Fin 23) + s 2 * place β 1 (9 : Fin 23) + s 3 * place β 1 (11 : Fin 23))) := by
  have pl : ∀ i : Fin 23, place β 1 i = (β : ℤ) ^ i.val := fun i => by rw [place, one_mul, Nat.cast_pow]
  simp only [out_eq, dot_eq, pl]; generalize (β : ℤ) = b
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, phaseV, twoV, phasesZ]; simp; ring

theorem left_point : leftT.val (R := ℤ) (place beta (10 * (10 * 23))) (place beta (10 * 23)) (place beta 23) (place beta 1) = Nest.val leftN := by
  simp only [Nest.val, Quad.val, leftT, leftN, outSum_eq, out_eq, sum_flat_fin, sum_map_fin, dotZ_eq, dot_phase_place, alongZ, Int.cast_id, List.map_map, Function.comp_def]

theorem right_point : rightT.val (R := ℤ) (place beta (10 * (10 * 23))) (place beta (10 * 23)) (place beta 23) (place beta 1) = Nest.val rightN := by
  simp only [Nest.val, Quad.val, rightT, rightN, outSum_eq, out_eq, List.map_append, List.sum_append, sum_flat_fin, sum_map_fin, dot_unit, Int.cast_id, List.map_map, Function.comp_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]

theorem vert_le : ∀ c s₁ s₂ s₃ i a, |vert c s₁ s₂ s₃ i a| ≤ 2 := by decide +kernel

theorem mono_le : ∀ c s₁ s₂ s₃ x, size (mono (vert c s₁ s₂ s₃ (pr x).2 - vert c s₁ s₂ s₃ (pr x).1)) ≤ 16 := by decide +kernel

theorem both_le : ∀ e x y, (bothT e x y).natAbs ≤ 18 := by decide +kernel

theorem right_le : (rightT.all fun A => decide (size A.1 ≤ 1) && decide (A.2.length ≤ 256) && A.2.all fun B => decide (size B.1 ≤ 1) && decide (B.2.length ≤ 3) && B.2.all fun C => decide (C.1.natAbs ≤ 2304) && decide (size C.2.1 ≤ 1) && decide (size C.2.2 ≤ 1740)) = true := by decide +kernel

/-- **The identity**, for all symmetric tables and wave vectors, over any commutative ring. -/
theorem form_zero {R : Type*} [CommRing R] (x y z : Fin 10 → R) (w : Fin 23 → R) : leftT.val x y z w + rightT.val x y z w = 0 := by
  have r := right_le
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at r
  rw [← Quad.val_append]
  refine Quad.zero (leftT ++ rightT) (β := beta) (M := 1740) (fun A hA B hB C hC => ?_) ?_ ?_ x y z w
  · rcases List.mem_append.1 hA with h | h
    · simp only [leftT, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h
      obtain ⟨c, s₁, s₂, s₃, e, rfl⟩ := h
      simp only [List.mem_map, List.mem_finRange, true_and] at hB; obtain ⟨x, rfl⟩ := hB
      simp only [List.mem_map, List.mem_finRange, true_and] at hC; obtain ⟨y, rfl⟩ := hC
      exact phase_size (vert_le _ _ _ _ _) (vert_le _ _ _ _ _) (vert_le _ _ _ _ _) (vert_le _ _ _ _ _)
    · exact (((r A h).2 B hB).2 C hC).2
  · rw [Quad.size_append]
    have l := Quad.size_le leftT 1740 16 10 16 10 18 16 (fun A hA => by
      simp only [leftT, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hA
      obtain ⟨c, s₁, s₂, s₃, e, rfl⟩ := hA
      refine ⟨mono_le _ _ _ _ _, by simp, fun B hB => ?_⟩
      simp only [List.mem_map, List.mem_finRange, true_and] at hB; obtain ⟨x, rfl⟩ := hB
      refine ⟨mono_le _ _ _ _ _, by simp, fun C hC => ?_⟩
      simp only [List.mem_map, List.mem_finRange, true_and] at hC; obtain ⟨y, rfl⟩ := hC
      exact ⟨both_le _ _ _, mono_le _ _ _ _ _⟩)
    have k := Quad.size_le rightT 1740 1 256 1 3 2304 1 (fun A hA => ⟨(r A hA).1.1, (r A hA).1.2, fun B hB => ⟨((r A hA).2 B hB).1.1, ((r A hA).2 B hB).1.2, fun C hC => (((r A hA).2 B hB).2 C hC).1⟩⟩)
    have ll : leftT.length = 240 := by simp [leftT]
    have lr : rightT.length = 20 := by simp [rightT]
    rw [ll] at l; rw [lr] at k
    have : beta = 17592186044416 := by norm_num [beta]
    omega
  · rw [Quad.val_append, left_point, right_point, ← Nest.val_append]; exact at_one

end RH.WaysJoins
