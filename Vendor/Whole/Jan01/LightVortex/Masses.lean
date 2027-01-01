import Vendor.Whole.Jan01.LightVortex.Forced
import Vendor.Whole.Dec31.ComputableEq.ComputableEq
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A mass is the length of a shadow: the eight masses of `E₈`, the second `φ` times the first

Tom, 2027-01-01: "chase this": whether the shadow picks out masses that can be held against data. In one case it does. `E₈` has a step of its own, of order 30, and the step turns one plane by the thirtieth part of a turn. The shadows of the 240 shortest charges on that plane have eight lengths.

* **`turn_shadow`**: for any diagram with two colours of node and any `p` with `A p = 2 cos θ · p`, the map that puts a node of the one colour at `pᵢ` and of the other at `−e^(−iθ) pᵢ` turns by `2θ` when the two halves of the diagram are reflected one after the other. So the shadow of the charge `i` has the length `pᵢ`.
* **`e8_perron`**: for `E₈` at `θ = π/30` the lengths `p` are, with `t = 2 cos(π/30)`: `1`, `φ`, `t`, `φ(t² − 1)/t`, `t² − 1`, `φt`, `t³ − 2t`, `φ(t² − 1)`.
* **`e8_masses`**: every one of the 240 roots has a shadow of one of these eight lengths, and each length belongs to 30 of them, one turn of the step.
* **`golden_mass`**: the second is `φ` times the first. `mass_values`: in numbers, `1.989 < t < 1.990`.

**What it is in nature.** Zamolodchikov (1989) found eight particles with these masses in the Ising chain at its critical point in a magnetic field. The first two were seen in cobalt niobate, with the ratio `φ` (Coldea and others, Science 327, 177, 2010). They are excitations of a magnet, not particles of the vacuum.
That the masses of that theory are these numbers is his theorem, and is not proved here; what is proved is that they are the lengths of the shadows.

**What it does not give.** The masses of electrons and quarks. For the shadow on space-time (`light_casts_mass`) the squared masses of the 240 rays of light of energy one were computed: 85 different numbers for each of the four turns, the largest less than 30 times the least, where the squares of the known masses differ by a factor above `10¹¹`. So those 240 numbers are not the masses of the known particles.

**Triviality check.** That the Coxeter plane of a diagram shows the Perron vector is classical (Steinberg; for the masses, Braden, Corrigan, Dorey and Sasaki, 1990). Proved here from the two reflections, for any two-coloured diagram.
-/

set_option autoImplicit false

noncomputable section

namespace RH.LightVortex

open Matrix Real
open scoped ComplexConjugate goldenRatio

/-! ## 1. The plane that the step turns -/

section Diagram

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → Bool)

/-- The reflection in all nodes of the colour `b`: `xᵢ` becomes the sum of its neighbours less `xᵢ` there. -/
def flipHalf (b : Bool) (x : Fin n → ℤ) : Fin n → ℤ := fun i => if c i = b then (A *ᵥ x) i - x i else x i

/-- The place of a node on the plane. -/
def node (p : Fin n → ℝ) (θ : ℝ) (i : Fin n) : ℂ := if c i then (p i : ℂ) else -(p i * Complex.exp (-(θ * Complex.I)))

/-- **The shadow of a charge on the plane of the step.** -/
def onPlane (p : Fin n → ℝ) (θ : ℝ) (x : Fin n → ℤ) : ℂ := ∑ i, (x i : ℂ) * node c p θ i

variable {A c}

theorem half_shadow {p : Fin n → ℝ} {θ : ℝ} (hs : Aᵀ = A) (hc : ∀ i j, c i = c j → A i j = 0) (hp : ∀ i, ∑ j, (A i j : ℝ) * p j = 2 * cos θ * p i) (x : Fin n → ℤ) :
    onPlane c p θ (flipHalf A c true x) = -conj (onPlane c p θ x) ∧ onPlane c p θ (flipHalf A c false x) = -(Complex.exp (-(2 * θ * Complex.I)) * conj (onPlane c p θ x)) := by
  obtain ⟨w, hw⟩ : ∃ w, w = Complex.exp (-(θ * Complex.I)) := ⟨_, rfl⟩
  have hwc : conj w = Complex.exp (θ * Complex.I) := by rw [hw, ← Complex.exp_conj]; simp
  have hww : w * conj w = 1 := by rw [hwc, hw, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hw2 : Complex.exp (-(2 * θ * Complex.I)) = w ^ 2 := by rw [hw, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hwt : w + conj w = 2 * cos θ := by rw [hwc, hw, Complex.ofReal_cos, Complex.cos]; ring_nf
  have hpC : ∀ i, ∑ j, (A i j : ℂ) * p j = 2 * cos θ * p i := fun i => by exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (hp i)
  have hsym : ∀ i j, A i j = A j i := fun i j => congrFun (congrFun hs j) i
  -- the sum over one colour of the neighbours, turned round
  have key : ∀ b : Bool, ∑ i, (if c i = b then ((A *ᵥ x) i : ℂ) * p i else 0) = ∑ j, (if c j = b then 0 else (x j : ℂ) * (2 * cos θ * p j)) := fun b => by
    have e : ∀ i, (if c i = b then ((A *ᵥ x) i : ℂ) * p i else 0) = ∑ j, if c i = b then (A i j : ℂ) * x j * p i else 0 := fun i => by
      split_ifs
      · simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
      · simp
    simp only [e]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : c j = b
    · rw [if_pos hj]
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : c i = b
      · rw [if_pos hi, hc i j (hi.trans hj.symm)]; simp
      · rw [if_neg hi]
    · rw [if_neg hj, ← hpC, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : c i = b
      · rw [if_pos hi, hsym i j]; ring
      · rw [if_neg hi, hc j i (by cases b <;> cases h1 : c i <;> cases h2 : c j <;> simp_all)]; simp
  have cS : conj (onPlane c p θ x) = ∑ i, (x i : ℂ) * conj (node c p θ i) := by
    rw [onPlane, map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; simp
  have cnode : ∀ i, conj (node c p θ i) = if c i then (p i : ℂ) else -(p i * conj w) := fun i => by
    unfold node; split_ifs <;> simp [hw]
  constructor
  · have e : ∀ i, ((flipHalf A c true x i : ℤ) : ℂ) * node c p θ i = (if c i = true then ((A *ᵥ x) i : ℂ) * p i else 0) + (if c i then -((x i : ℂ) * p i) else -((x i : ℂ) * (p i * w))) := fun i => by
      unfold flipHalf node; rw [← hw]; split_ifs <;> push_cast <;> ring
    rw [onPlane]
    simp only [e]
    rw [Finset.sum_add_distrib, key, cS, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cnode]
    cases c i
    · simp only [Bool.false_eq_true, if_false]; linear_combination (-(x i : ℂ) * p i) * hwt
    · simp
  · have e : ∀ i, ((flipHalf A c false x i : ℤ) : ℂ) * node c p θ i = -w * (if c i = false then ((A *ᵥ x) i : ℂ) * p i else 0) + (if c i then (x i : ℂ) * p i else (x i : ℂ) * (p i * w)) := fun i => by
      unfold flipHalf node; rw [← hw]; cases c i <;> simp <;> ring
    rw [onPlane]
    simp only [e]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, key, cS, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib, hw2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [cnode]
    cases c i
    · simp only [Bool.false_eq_true, if_false, if_true]; linear_combination (-(x i : ℂ) * p i * w) * hww
    · simp only [if_true, Bool.true_eq_false, if_false]; linear_combination ((x i : ℂ) * p i * w) * hwt - (x i : ℂ) * p i * hww

/-- **The step turns the plane by `2θ`.** -/
theorem turn_shadow {p : Fin n → ℝ} {θ : ℝ} (hs : Aᵀ = A) (hc : ∀ i j, c i = c j → A i j = 0) (hp : ∀ i, ∑ j, (A i j : ℝ) * p j = 2 * cos θ * p i) (x : Fin n → ℤ) :
    onPlane c p θ (flipHalf A c true (flipHalf A c false x)) = Complex.exp (2 * θ * Complex.I) * onPlane c p θ x := by
  rw [(half_shadow hs hc hp _).1, (half_shadow hs hc hp _).2, map_neg, neg_neg, map_mul, Complex.conj_conj, ← Complex.exp_conj]
  congr 2; simp [Complex.conj_ofNat]

/-- The shadow of a node has the length `pᵢ`. -/
theorem node_length {p : Fin n → ℝ} (θ : ℝ) (i : Fin n) : ‖onPlane c p θ (Pi.single i 1)‖ = |p i| := by
  have e : onPlane c p θ (Pi.single i 1) = node c p θ i := by
    rw [onPlane, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; rw [Pi.single_eq_of_ne hj, Int.cast_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [e, node]
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

end Diagram

/-! ## 2. `E₈` -/

/-- The neighbours in the diagram of `E₈`. -/
def e8A : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 1, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0, 0, 0; 1, 0, 0, 1, 0, 0, 0, 0; 0, 1, 1, 0, 1, 0, 0, 0;
    0, 0, 0, 1, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0, 1, 0; 0, 0, 0, 0, 0, 1, 0, 1; 0, 0, 0, 0, 0, 0, 1, 0]

theorem e8A_eq : e8A = 2 - CartanMatrix.E₈ := by decide

/-- Its two colours. -/
def e8c : Fin 8 → Bool := ![true, false, false, true, false, true, false, true]

/-- The step of `E₈`: the one half reflected after the other. -/
def e8step (x : Fin 8 → ℤ) : Fin 8 → ℤ := flipHalf e8A e8c true (flipHalf e8A e8c false x)

/-- `2 cos(π/30)`. -/
def tt : ℝ := 2 * cos (π / 30)

/-- **The eight masses**, at the nodes of the diagram. -/
def mass8 : Fin 8 → ℝ := ![φ, φ * (tt ^ 2 - 1) / tt, φ * tt, φ * (tt ^ 2 - 1), tt ^ 3 - 2 * tt, tt ^ 2 - 1, tt, 1]

theorem tt_pos : 0 < tt := mul_pos two_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)

/-- The equation of `2 cos(π/30)` over the golden field. -/
theorem tt_eq : tt ^ 4 - (3 + φ) * tt ^ 2 + (1 + φ) = 0 := by
  obtain ⟨c, hc⟩ : ∃ c, c = cos (π / 15) := ⟨_, rfl⟩
  have h1 : tt ^ 2 = 2 * c + 2 := by
    have := cos_sq (π / 30)
    rw [show 2 * (π / 30) = π / 15 by ring, ← hc] at this
    rw [tt, mul_pow, this]; ring
  have h5 : cos (π / 5) = φ / 2 := by rw [cos_pi_div_five, goldenRatio]; ring
  have hφ := goldenRatio_sq
  have h25 : cos (2 * π / 5) = (φ - 1) / 2 := by
    rw [show 2 * π / 5 = 2 * (π / 5) by ring, cos_two_mul, h5]; linear_combination hφ / 2
  have h45 : cos (4 * π / 5) = -φ / 2 := by
    rw [show 4 * π / 5 = π - π / 5 by ring, cos_pi_sub, h5]; ring
  have h23 : cos (2 * π / 3) = -1 / 2 := by rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]; ring
  have s : c + cos (11 * π / 15) = (φ - 1) / 2 := by
    rw [hc, cos_add_cos, show (π / 15 + 11 * π / 15) / 2 = 2 * π / 5 by ring, show (π / 15 - 11 * π / 15) / 2 = -(π / 3) by ring, cos_neg, cos_pi_div_three, h25]; ring
  have q : 2 * (c * cos (11 * π / 15)) = (-φ - 1) / 2 := by
    have h := cos_add_cos (4 * π / 5) (2 * π / 3)
    rw [show (4 * π / 5 + 2 * π / 3) / 2 = 11 * π / 15 by ring, show (4 * π / 5 - 2 * π / 3) / 2 = π / 15 by ring, ← hc, h45, h23] at h
    linarith
  have hcq : 4 * c ^ 2 - 2 * (φ - 1) * c - (1 + φ) = 0 := by
    have h : cos (11 * π / 15) = (φ - 1) / 2 - c := by linarith
    rw [h] at q; linarith
  have e4 : tt ^ 4 = (2 * c + 2) ^ 2 := by rw [← h1]; ring
  rw [e4, h1]; linear_combination hcq

/-- **The masses are the steady load of the diagram**: each is `2 cos(π/30)` times less than the sum of its neighbours'. -/
theorem e8_perron (i : Fin 8) : ∑ j, (e8A i j : ℝ) * mass8 j = 2 * cos (π / 30) * mass8 i := by
  have h := tt_eq
  have h0 := tt_pos.ne'
  have e : 2 * cos (π / 30) = tt := rfl
  rw [e]
  fin_cases i <;> simp [e8A, mass8, Fin.sum_univ_eight]
  · ring
  · field_simp
  · ring
  · field_simp; linear_combination 2 * (1 - φ) * h + 2 * (1 - tt ^ 2) * goldenRatio_sq
  · linear_combination -h
  · ring
  · ring

/-- **The step turns the plane by the thirtieth part of a turn.** -/
theorem e8_turn (x : Fin 8 → ℤ) : onPlane e8c mass8 (π / 30) (e8step x) = Complex.exp (2 * (π / 30 : ℝ) * Complex.I) * onPlane e8c mass8 (π / 30) x :=
  turn_shadow (by decide) (fun i j => by fin_cases i <;> fin_cases j <;> simp [e8c, e8A]) e8_perron x

/-- The step as a matrix. -/
def e8M : Matrix (Fin 8) (Fin 8) ℤ := !![0, 0, -1, 1, 0, 0, 0, 0; 0, -1, 0, 1, 0, 0, 0, 0; 1, 0, -1, 1, 0, 0, 0, 0; 1, -1, -1, 2, -1, 1, 0, 0; 0, 0, 0, 1, -1, 1, 0, 0; 0, 0, 0, 1, -1, 1, -1, 1; 0, 0, 0, 0, 0, 1, -1, 1; 0, 0, 0, 0, 0, 1, -1, 0]

theorem e8step_eq (x : Fin 8 → ℤ) : e8step x = e8M *ᵥ x := by
  funext i
  fin_cases i <;> simp [e8step, flipHalf, e8c, e8A, e8M, mulVec, dotProduct, Fin.sum_univ_eight] <;> ring

/-- The place of the node `i` after `k` steps. -/
def place (i : Fin 8) (k : ℕ) : Fin 8 → ℤ := fun a => (e8M ^ k) a i

theorem place_eq (i : Fin 8) (k : ℕ) : place i k = e8step^[k] (Pi.single i 1) := by
  induction k with
  | zero => funext a; simp [place, Matrix.one_apply, Pi.single_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih, e8step_eq]
    funext a
    simp only [place, pow_succ', Matrix.mul_apply, mulVec, dotProduct]

/-- **The 240 roots are the eight nodes, each in its 30 places of one turn.** -/
theorem roots_are_places : ((List.finRange 8).flatMap fun i => (List.range 30).map (place i)).Perm RH.E8Hodge.rootList := by decide +kernel

theorem mass8_pos (i : Fin 8) : 0 < mass8 i := by
  have h1 : 1.9 < tt ^ 2 := by
    have h := cos_lt_cos_of_nonneg_of_le_pi_div_two (x := π / 30) (y := π / 4) (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos])
    have h2 : cos (π / 4) ^ 2 = 1 / 2 := by rw [cos_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
    have h3 : 0 < cos (π / 4) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    rw [tt, mul_pow]; nlinarith
  have h2 : 2 < tt ^ 2 := by
    have h := cos_lt_cos_of_nonneg_of_le_pi_div_two (x := π / 30) (y := π / 4) (by positivity) (by linarith [pi_pos]) (by linarith [pi_pos])
    have h2 : cos (π / 4) ^ 2 = 1 / 2 := by rw [cos_pi_div_four, div_pow, sq_sqrt (by norm_num)]; norm_num
    have h3 : 0 < cos (π / 4) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
    rw [tt, mul_pow]; nlinarith
  have hp := goldenRatio_pos
  have ht := tt_pos
  have h3 : 0 < tt ^ 2 - 1 := by linarith
  fin_cases i
  · exact hp
  · exact div_pos (mul_pos hp h3) ht
  · exact mul_pos hp ht
  · exact mul_pos hp h3
  · show 0 < tt ^ 3 - 2 * tt
    nlinarith
  · exact h3
  · exact ht
  · exact one_pos

theorem place_length (i : Fin 8) (k : ℕ) : ‖onPlane e8c mass8 (π / 30) (place i k)‖ = mass8 i := by
  rw [place_eq]
  induction k with
  | zero => rw [Function.iterate_zero_apply, node_length, abs_of_pos (mass8_pos i)]
  | succ k ih => rw [Function.iterate_succ_apply', e8_turn, norm_mul, ih, show 2 * ((π / 30 : ℝ) : ℂ) * Complex.I = ((2 * (π / 30) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **The eight masses of `E₈` are the lengths of the shadows of its roots**: the 240 roots are the 30 places of each of the eight nodes, each once, and at every place of the node `i` the shadow on the plane that the step turns has the length `mass8 i`. -/
theorem e8_masses : RH.E8Hodge.rootList.Nodup ∧ (((List.finRange 8).flatMap fun i => (List.range 30).map (place i)).Perm RH.E8Hodge.rootList) ∧ ∀ i k, ‖onPlane e8c mass8 (π / 30) (place i k)‖ = mass8 i :=
  ⟨by decide +kernel, roots_are_places, place_length⟩

/-- **The second mass is `φ` times the first.** -/
theorem golden_mass : mass8 0 = φ * mass8 7 := by simp [mass8]

/-- The masses in the order of their size. -/
theorem mass_order : mass8 7 < mass8 0 ∧ mass8 0 < mass8 6 ∧ mass8 6 < mass8 1 ∧ mass8 1 < mass8 5 ∧ mass8 5 < mass8 2 ∧ mass8 2 < mass8 4 ∧ mass8 4 < mass8 3 := by
  have h5 : √5 ^ 2 = 5 := sq_sqrt (by norm_num)
  have h50 := sqrt_nonneg 5
  have p1 : 1.618 < φ := by rw [goldenRatio]; nlinarith
  have p2 : φ < 1.6181 := by rw [goldenRatio]; nlinarith
  have ht := tt_pos
  have he := tt_eq
  have hsq : 3.956 < tt ^ 2 ∧ tt ^ 2 < 3.9567 := by
    have h2 : 2 < tt ^ 2 := by
      have h := mass8_pos 4
      have : 0 < tt * (tt ^ 2 - 2) := by have e : mass8 4 = tt ^ 3 - 2 * tt := rfl
                                         rw [e] at h; linarith
      linarith [(pos_iff_pos_of_mul_pos this).1 ht]
    constructor <;> nlinarith
  have t1 : 1.98897 < tt := by nlinarith
  have t2 : tt < 1.98915 := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (1 : ℝ) < φ; linarith
  · show φ < tt; linarith
  · show tt < φ * (tt ^ 2 - 1) / tt; rw [lt_div_iff₀ ht]; nlinarith
  · show φ * (tt ^ 2 - 1) / tt < tt ^ 2 - 1; rw [div_lt_iff₀ ht]; nlinarith
  · show tt ^ 2 - 1 < φ * tt; nlinarith
  · show φ * tt < tt ^ 3 - 2 * tt; nlinarith
  · show tt ^ 3 - 2 * tt < φ * (tt ^ 2 - 1); nlinarith

end RH.LightVortex

end

#print axioms RH.LightVortex.turn_shadow
#print axioms RH.LightVortex.tt_eq
#print axioms RH.LightVortex.e8_perron
#print axioms RH.LightVortex.e8_turn
#print axioms RH.LightVortex.roots_are_places
#print axioms RH.LightVortex.e8_masses
#print axioms RH.LightVortex.golden_mass
#print axioms RH.LightVortex.mass_order
