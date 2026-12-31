import Vendor.Whole.Dec30.WaysJoins.Rungs

/-!
# The splitting on each rung

Tom, 2026-12-30: "see if we can use the mechanism of number theory frobiewus and get to the physics", "the split is frobius around the circle".

* **`rung_split`**: take the law of the odd rung `m`. In every direction its waves at `1 + s q²`, `s` going to `s₀`, have `|s₀| = 2 |N(m)| / (m r(m)) · split3 n`: `N(m) = rungNum m = Σ (a₀⁴ − 6 a₀² a₁² + a₁⁴)` over the sites of the square grid at the square distance `m`, and `r(m)` the number of those sites. For `m = 1` it is Regge's.
* **`star_quartic`**, `cone_four`: over a whole rung the fourth powers add up to nothing on the light cone, since the units keep no form of the fourth degree. `classFour_zero`, `classFour_others`: over the three classes of holes they are `N, −N/2, −N/2` along an axis. So there the splitting comes from what the three classes do not share.
* `rung_eight`: the condition of the rung on the light cone, along an axis: `−r N² / 192`. **`rung_limit`**: along a wave at `1 + s q²`, in every direction, over `q⁸`, it goes to `(3 m² r³ / 16) (s₀² − c²)`.

**What it teaches.** The units keep no form of the fourth degree, but `ω` turns the three classes round, and a form of the fourth degree that it turns by a cube root of 1 does not add up to 0 class by class. `N(m)` is the sum of such a form over the rung, and so belongs to weight 2 + 4 = 6; the `r(m)` in the denominator belongs to weight 2. What `N(m)` is stands in `RungForm.lean`. Rungs 1 and 3 have the same splitting: `2·4/(1·8) = 2·48/(3·32) = 1`.

**Triviality check.** The law of a rung is made here, and is not derived from an action.
**Shown elsewhere.** That the law of a rung has waves at both speeds where `N(m) ≠ 0` (`rung_waves`, `RungWaves.lean`).
**Not shown.** That no waves depart from light by more than every multiple of `q²`. Even rungs.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open MvPolynomial Filter Topology Asymptotics
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. No form of the fourth degree -/

/-- A kept polynomial of the fourth degree is 0 on the light cone. -/
theorem cone_four {P : MvPolynomial (Fin 4) ℂ} (hd : P.IsHomogeneous 4) (hP : Kept fun K => MvPolynomial.eval K P) (a b c d : ℂ) : MvPolynomial.eval (cone a b c d) P = 0 := by
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have J : (1 + Complex.I) ^ 4 = -4 := by linear_combination (Complex.I ^ 2 + 4 * Complex.I + 5) * I2
  have J' : ((1 + Complex.I) / 2) ^ 4 = -1 / 4 := by linear_combination J / 16
  have f1 : IsForm 4 fun a b => MvPolynomial.eval (cone a b c d) P := by
    obtain ⟨k, hk⟩ := plane_form hd (cone 1 0 c d) (cone 0 1 c d); exact ⟨k, fun a b => by rw [← hk a b]; show MvPolynomial.eval _ P = MvPolynomial.eval _ P; rw [cone_left a b]⟩
  have L : ∀ a b, MvPolynomial.eval (cone ((1 + Complex.I) / 2 * (a + b)) ((1 - Complex.I) / 2 * (b - a)) c d) P = MvPolynomial.eval (cone a b c d) P := fun a b => by
    rw [← (cone_units a b c d).2.2.1]; exact hP leftW (by simp [units6]) _
  have l1 : MvPolynomial.eval (cone 1 1 c d) P = -4 * MvPolynomial.eval (cone 1 0 c d) P := by
    rw [← L 1 1, show (1 + Complex.I) / 2 * (1 + 1) = (1 + Complex.I) * 1 by ring, show (1 - Complex.I) / 2 * (1 - 1) = (1 + Complex.I) * 0 by ring, (cone_scale hd _ _ _ _ _).1, J]
  have l2 : MvPolynomial.eval (cone 1 Complex.I c d) P = -4 * MvPolynomial.eval (cone 1 0 c d) P := by
    rw [← L 1 0, show (1 + Complex.I) / 2 * (1 + 0) = (1 + Complex.I) / 2 * 1 by ring, show (1 - Complex.I) / 2 * (0 - 1) = (1 + Complex.I) / 2 * Complex.I by linear_combination (-1 / 2 : ℂ) * I2, (cone_scale hd _ _ _ _ _).1, J']; ring
  exact kept_four f1 (kept_left hP c d) l1 l2 a b

/-! ## 2. The fourth powers over a rung, along an axis -/

/-- **The number of the rung**: `Σ (a₀⁴ − 6 a₀² a₁² + a₁⁴)` over the sites of the square grid at the square distance `m`. -/
def rungNum (m : ℕ) : ℤ := ∑ a ∈ four m, (a 0 ^ 4 - 6 * a 0 ^ 2 * a 1 ^ 2 + a 1 ^ 4)

/-- `K·z` for a wave of light along the first axis of space with the wave number 1. -/
def lineOf (z : V4) : ℂ := (Complex.I * z 0 + z 1) / 2

theorem axis_line (z : V4) : ∑ i, inTime 1 ![1, 0, 0] i * (z i : ℂ) / 2 = lineOf z := by
  rw [Fin.sum_univ_four]; simp [inTime, lineOf]; ring

theorem axis_null : ∑ i, inTime 1 ![1, 0, 0] i ^ 2 = 0 := by
  rw [Fin.sum_univ_four]; simp [inTime]

/-- The whole rung gives nothing. -/
theorem star_quartic (m : ℕ) : ∑ z ∈ star m, lineOf z ^ 4 = 0 := by
  let P : MvPolynomial (Fin 4) ℂ := ∑ z ∈ star m, (∑ i, C ((z i : ℂ) / 2) * X i) ^ 4
  have ev : ∀ K, MvPolynomial.eval K P = ∑ z ∈ star m, (∑ i, K i * (z i : ℂ) / 2) ^ 4 := fun K => by
    simp only [P, map_sum, map_pow, map_mul, eval_C, eval_X]
    exact Finset.sum_congr rfl fun z _ => by congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have hd : P.IsHomogeneous 4 := IsHomogeneous.sum _ _ _ fun z _ => by
    have h : (∑ i, C ((z i : ℂ) / 2) * X i : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
    simpa using h.pow 4
  have hk : Kept fun K => MvPolynomial.eval K P := fun g hg K => by
    obtain ⟨b', hb', -, hl, -, inj'⟩ := units_line_back g hg
    show MvPolynomial.eval (g K) P = MvPolynomial.eval K P
    rw [ev, ev]
    refine Finset.sum_nbij b' (fun z hz => star_back hb' hz) (fun y hy z hz h => inj' y z (mem_star.1 hy).1 (mem_star.1 hz).1 h) (Finset.surjOn_of_injOn_of_card_le b' (fun z hz => star_back hb' hz) (fun y hy z hz h => inj' y z (mem_star.1 hy).1 (mem_star.1 hz).1 h) le_rfl) fun z hz => ?_
    rw [hl K z (mem_star.1 hz).1]
  have c := light_cone (a := 1) (b := 0) (by simp)
  have ax : axisSpinor 1 0 = ![1, 0, 0] := by funext i; fin_cases i <;> simp [axisSpinor]
  have z := cone_four hd hk (2 * Complex.I * 1) (2 * Complex.I * 0) (starRingEnd ℂ 1) (starRingEnd ℂ 0)
  rw [← c, ax, ev] at z
  simpa only [axis_line] using z


/-- A mirror of the lattice that exchanges the second and the third class of holes. -/
def mirror (z : V4) : V4 := ![z 0, z 1, z 2, -z 3]

theorem mirror_star {m : ℕ} {z : V4} (hz : z ∈ star m) : mirror z ∈ star m := by
  obtain ⟨⟨p1, p2, p3⟩, n⟩ := mem_star.1 hz
  refine mem_star.2 ⟨?_, ?_⟩
  · show z 0 % 2 = z 1 % 2 ∧ z 1 % 2 = z 2 % 2 ∧ z 2 % 2 = -z 3 % 2; omega
  · show z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + (-z 3) ^ 2 = 4 * m; rw [neg_sq]; exact n

theorem mirror_kind {z : V4} (hz : isPoint z) : kind z = 1 ↔ kind (mirror z) = 2 := by
  obtain ⟨p1, p2, p3⟩ := hz
  have e : kind (mirror z) = if z 0 % 2 = 0 then 0 else if (z 0 + z 1 + z 2 + -z 3) % 4 = 0 then 1 else 2 := rfl
  rw [e, kind]
  by_cases p : z 0 % 2 = 0
  · rw [if_pos p, if_pos p]; decide
  · rw [if_neg p, if_neg p]
    by_cases q : (z 0 + z 1 + z 2 + z 3) % 4 = 0
    · rw [if_pos q, if_neg (by omega)]; decide
    · rw [if_neg q, if_pos (by omega)]; decide

/-- The fourth powers over one class. -/
def classFour (m : ℕ) (d : Fin 3) : ℂ := ∑ z ∈ star m, if kind z = d then lineOf z ^ 4 else 0

theorem classFour_zero (m : ℕ) : classFour m 0 = rungNum m := by
  rw [classFour, sum_even_class]
  have f : ∑ a ∈ four m, lineOf (a + a) ^ 4 = ∑ a ∈ four m, lineOf (![-a 0, a 1, a 2, a 3] + ![-a 0, a 1, a 2, a 3]) ^ 4 := by
    refine Finset.sum_nbij' (fun a => ![-a 0, a 1, a 2, a 3]) (fun a => ![-a 0, a 1, a 2, a 3]) (fun a ha => ?_) (fun a ha => ?_) (fun a _ => ?_) (fun a _ => ?_) (fun a _ => ?_)
    · have := mem_four.1 ha; exact mem_four.2 (by show (-a 0) ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = m; rw [neg_sq]; exact this)
    · have := mem_four.1 ha; exact mem_four.2 (by show (-a 0) ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = m; rw [neg_sq]; exact this)
    · funext i; fin_cases i <;> simp
    · funext i; fin_cases i <;> simp
    · congr 1; simp [lineOf]
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have g : ∀ a : V4, lineOf (a + a) ^ 4 + lineOf (![-a 0, a 1, a 2, a 3] + ![-a 0, a 1, a 2, a 3]) ^ 4 = 2 * ((a 0 : ℂ) ^ 4 - 6 * (a 0 : ℂ) ^ 2 * (a 1 : ℂ) ^ 2 + (a 1 : ℂ) ^ 4) := fun a => by
    simp only [lineOf, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; push_cast
    linear_combination (2 * (a 0 : ℂ) ^ 4 * (Complex.I ^ 2 - 1) + 12 * (a 0 : ℂ) ^ 2 * (a 1 : ℂ) ^ 2) * I2
  have t : 2 * ∑ a ∈ four m, lineOf (a + a) ^ 4 = 2 * (rungNum m : ℂ) := by
    rw [two_mul]; nth_rw 2 [f]; rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ => g a, ← Finset.mul_sum, rungNum]; push_cast; rfl
  exact mul_left_cancel₀ two_ne_zero t

theorem classFour_others (m : ℕ) : classFour m 1 = -(rungNum m : ℂ) / 2 ∧ classFour m 2 = -(rungNum m : ℂ) / 2 := by
  have a : classFour m 1 = classFour m 2 := by
    refine Finset.sum_nbij' mirror mirror (fun z hz => mirror_star hz) (fun z hz => mirror_star hz) (fun z _ => ?_) (fun z _ => ?_) (fun z hz => ?_)
    · funext i; fin_cases i <;> simp [mirror]
    · funext i; fin_cases i <;> simp [mirror]
    · have k := mirror_kind (mem_star.1 hz).1
      have l : lineOf (mirror z) = lineOf z := rfl
      rw [l]
      by_cases h : kind z = 1
      · rw [if_pos h, if_pos (k.1 h)]
      · rw [if_neg h, if_neg fun q => h (k.2 q)]
  have s : classFour m 0 + classFour m 1 + classFour m 2 = 0 := by
    rw [← star_quartic m, classFour, classFour, classFour, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    generalize kind z = d; fin_cases d <;> simp
  rw [classFour_zero, ← a] at s
  constructor
  · linear_combination s / 2
  · rw [← a]; linear_combination s / 2

/-! ## 3. The condition on the light cone -/

theorem cos_six {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖Complex.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24)‖ ≤ ‖z‖ ^ 6 := by
  have I2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have n1 : ‖z * Complex.I‖ = ‖z‖ := by simp
  have n2 : ‖-z * Complex.I‖ = ‖z‖ := by simp
  have a := Complex.exp_bound (x := z * Complex.I) (by rw [n1]; exact hz) (n := 6) (by norm_num)
  have b := Complex.exp_bound (x := -z * Complex.I) (by rw [n2]; exact hz) (n := 6) (by norm_num)
  have p : 0 ≤ ‖z‖ ^ 6 := by positivity
  rw [n1] at a; rw [n2] at b
  have a' := a.trans (mul_le_of_le_one_right p (by norm_num [Nat.factorial]))
  have b' := b.trans (mul_le_of_le_one_right p (by norm_num [Nat.factorial]))
  have e : Complex.cos z - (1 - z ^ 2 / 2 + z ^ 4 / 24) = ((Complex.exp (z * Complex.I) - ∑ k ∈ Finset.range 6, (z * Complex.I) ^ k / (k.factorial : ℂ)) + (Complex.exp (-z * Complex.I) - ∑ k ∈ Finset.range 6, (-z * Complex.I) ^ k / (k.factorial : ℂ))) / 2 := by
    rw [Complex.cos]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast [Nat.factorial]
    linear_combination (z ^ 2 / 2 + z ^ 4 / 24 * (Complex.I ^ 2 - 1)) * I2
  rw [e, norm_div]
  have t := norm_add_le (Complex.exp (z * Complex.I) - ∑ k ∈ Finset.range 6, (z * Complex.I) ^ k / (k.factorial : ℂ)) (Complex.exp (-z * Complex.I) - ∑ k ∈ Finset.range 6, (-z * Complex.I) ^ k / (k.factorial : ℂ))
  have two : ‖(2 : ℂ)‖ = 2 := by simp
  rw [two, div_le_iff₀ (by norm_num)]; linarith

theorem cos_quart (x : ℂ) : Tendsto (fun t : ℂ => (1 - Complex.cos (t * x) - (t * x) ^ 2 / 2) / t ^ 4) (𝓝[≠] 0) (𝓝 (-x ^ 4 / 24)) := by
  have l : Tendsto (fun t : ℂ => ‖t * x‖) (𝓝[≠] 0) (𝓝 0) := by
    have c : Continuous fun t : ℂ => ‖t * x‖ := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have g : Tendsto (fun t : ℂ => ‖x‖ ^ 6 * ‖t‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have c : Continuous fun t : ℂ => ‖x‖ ^ 6 * ‖t‖ ^ 2 := by fun_prop
    simpa using (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have z : Tendsto (fun t : ℂ => (1 - Complex.cos (t * x) - (t * x) ^ 2 / 2) / t ^ 4 - -x ^ 4 / 24) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ g
    filter_upwards [l.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1)), self_mem_nhdsWithin] with t ht h0
    have h0 : t ≠ 0 := h0
    have p : 0 < ‖t‖ := norm_pos_iff.2 h0
    have e : (1 - Complex.cos (t * x) - (t * x) ^ 2 / 2) / t ^ 4 - -x ^ 4 / 24 = -(Complex.cos (t * x) - (1 - (t * x) ^ 2 / 2 + (t * x) ^ 4 / 24)) / t ^ 4 := by field_simp; ring
    rw [e, norm_div, norm_neg, norm_pow, div_le_iff₀ (by positivity)]
    refine (cos_six ht).trans (le_of_eq ?_)
    rw [norm_mul]; ring
  have := z.add_const (-x ^ 4 / 24); simpa using this

/-- By pairs, the sum of the phases over a class is a sum of cosines. -/
theorem Law.cosine (L : Law) (K : Fin 4 → ℂ) (d : Option (Fin 3)) : L.sum (phase K) d = L.sum (fun z => Complex.cos (∑ i, K i * (z i : ℂ) / 2)) d := by
  have a := (L.sum_even (phase K) d).1; have b := (L.sum_even (fun z => phase K (backI z)) d).1
  have s : L.sum (fun z => phase K z + phase K (backI (backI z))) d = 2 * L.sum (phase K) d := by rw [L.sum_add, b, a]; ring
  have r : ∀ z : V4, phase K z + phase K (backI (backI z)) = 2 * Complex.cos (∑ i, K i * (z i : ℂ) / 2) := fun z => by
    rw [Complex.two_cos, phase, phase]; congr 2
    · rw [mul_comm]
    · simp only [Fin.sum_univ_four]; simp [backI]; ring
  simp only [r] at s
  rw [L.sum_mul] at s; exact (mul_left_cancel₀ two_ne_zero s).symm

/-- On the light cone the sums over the sites and over a class of the rung differ in the fourth power of the wave number, by the fourth powers over the class. -/
theorem rung_gap {m : ℕ} (hm : Odd m) (d : Fin 3) :
    Tendsto (fun t : ℂ => ((rungLaw m hm).sum (phase (t • inTime 1 ![1, 0, 0])) none - (rungLaw m hm).sum (phase (t • inTime 1 ![1, 0, 0])) (some d)) / t ^ 4) (𝓝[≠] 0) (𝓝 (-classFour m d / 24)) := by
  set L := rungLaw m hm with hL
  have n0 := rung_numbers hm
  rw [← hL] at n0
  have li : ∀ (t : ℂ) (z : V4), ∑ i, (t • inTime 1 ![1, 0, 0]) i * (z i : ℂ) / 2 = t * lineOf z := fun t z => by
    rw [← axis_line, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have sites : ∀ t : ℂ, L.sum (phase (t • inTime 1 ![1, 0, 0])) none = L.mass (some d) := fun t => by
    rw [(L.same d).1, n0.2.1, hL, rung_sum]; simp [phase]
  have second : ∑ z ∈ star m, (if some (kind z) = some d then lineOf z ^ 2 else 0) = 0 := by
    have r := L.round (inTime 1 ![1, 0, 0]) (some d)
    rw [axis_null, zero_mul, zero_div, hL, rung_sum] at r
    simpa only [reduceCtorEq, if_false, zero_add, axis_line] using r
  have e : ∀ t : ℂ, t ≠ 0 → (L.sum (phase (t • inTime 1 ![1, 0, 0])) none - L.sum (phase (t • inTime 1 ![1, 0, 0])) (some d)) / t ^ 4 = ∑ z ∈ star m, if kind z = d then (1 - Complex.cos (t * lineOf z) - (t * lineOf z) ^ 2 / 2) / t ^ 4 else 0 := fun t _ => by
    rw [sites, L.cosine, Law.mass, hL, rung_sum, rung_sum]
    simp only [reduceCtorEq, if_false, zero_add, li]
    have z : ∑ z ∈ star m, (if some (kind z) = some d then (t * lineOf z) ^ 2 / 2 else 0) = 0 := by
      have : ∀ z ∈ star m, (if some (kind z) = some d then (t * lineOf z) ^ 2 / 2 else 0) = t ^ 2 / 2 * (if some (kind z) = some d then lineOf z ^ 2 else 0) := fun z _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, second, mul_zero]
    have q : ∑ z ∈ star m, (if kind z = d then (1 - Complex.cos (t * lineOf z) - (t * lineOf z) ^ 2 / 2) / t ^ 4 else 0) = (∑ z ∈ star m, (if some (kind z) = some d then (1 : ℂ) else 0) - ∑ z ∈ star m, (if some (kind z) = some d then Complex.cos (t * lineOf z) else 0) -
        ∑ z ∈ star m, (if some (kind z) = some d then (t * lineOf z) ^ 2 / 2 else 0)) / t ^ 4 := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun z _ => ?_
      simp only [Option.some.injEq]; split_ifs <;> simp
    rw [q, z, sub_zero]
  have lim : Tendsto (fun t : ℂ => ∑ z ∈ star m, if kind z = d then (1 - Complex.cos (t * lineOf z) - (t * lineOf z) ^ 2 / 2) / t ^ 4 else 0) (𝓝[≠] 0) (𝓝 (∑ z ∈ star m, if kind z = d then -lineOf z ^ 4 / 24 else 0)) := by
    refine tendsto_finsetSum _ fun z _ => ?_
    split_ifs
    · exact cos_quart _
    · exact tendsto_const_nhds
  have v : ∑ z ∈ star m, (if kind z = d then -lineOf z ^ 4 / 24 else 0) = -classFour m d / 24 := by
    rw [classFour, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
  rw [v] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (e t ht).symm

/-- **The condition of the rung on the light cone**, over the eighth power of the wave number. -/
theorem rung_eight {m : ℕ} (hm : Odd m) : Tendsto (fun t : ℂ => (rungLaw m hm).cond (t • inTime 1 ![1, 0, 0]) / t ^ 8) (𝓝[≠] 0) (𝓝 (-((four m).card * (rungNum m : ℂ) ^ 2) / 192)) := by
  set L := rungLaw m hm with hL
  have g := rung_gap hm
  rw [← hL] at g
  have g0 := g 0; have g1 := g 1; have g2 := g 2
  rw [classFour_zero] at g0; rw [(classFour_others m).1] at g1; rw [(classFour_others m).2] at g2
  have M : ∀ t : ℂ, L.sum (phase (t • inTime 1 ![1, 0, 0])) none = (four m).card := fun t => by rw [hL, rung_sum]; simp [phase]
  have t4 : Tendsto (fun t : ℂ => t ^ 4) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((continuous_pow 4).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have lim := ((((((g0.mul g1).add (g1.mul g2)).add (g2.mul g0)).const_mul 2).sub (((g0.pow 2).add (g1.pow 2)).add (g2.pow 2))).const_mul ((four m).card : ℂ)).sub (((((g0.mul g1).mul g2).const_mul 2)).mul t4)
  have val : ((four m).card : ℂ) * (2 * (-(rungNum m : ℂ) / 24 * (-(-(rungNum m : ℂ) / 2) / 24) + -(-(rungNum m : ℂ) / 2) / 24 * (-(-(rungNum m : ℂ) / 2) / 24) + -(-(rungNum m : ℂ) / 2) / 24 * (-(rungNum m : ℂ) / 24)) -
      ((-(rungNum m : ℂ) / 24) ^ 2 + (-(-(rungNum m : ℂ) / 2) / 24) ^ 2 + (-(-(rungNum m : ℂ) / 2) / 24) ^ 2)) - 2 * (-(rungNum m : ℂ) / 24 * (-(-(rungNum m : ℂ) / 2) / 24) * (-(-(rungNum m : ℂ) / 2) / 24)) * 0 = -((four m).card * (rungNum m : ℂ) ^ 2) / 192 := by ring
  rw [val] at lim
  refine lim.congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht : t ≠ 0 := ht
    rw [Law.cond, M]; field_simp; ring

/-- The rung is not empty: every number is a sum of four squares. -/
theorem four_pos (m : ℕ) : (four m).card ≠ 0 := by
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares m
  refine Finset.card_ne_zero_of_mem (a := ![(a : ℤ), b, c, d]) (mem_four.2 ?_)
  show (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = m
  exact_mod_cast h

/-- **The condition of the rung along a wave at `1 + s q²`**, over `q⁸`: it goes to `A (s0² − c²)` with `A = 3 m² r³ / 16` and `c = 2 N / (m r) · split3 n`, in every direction `n`. -/
theorem rung_limit {m : ℕ} (hm : Odd m) {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {s : ℝ → ℝ} {s0 : ℝ} (hs : Tendsto s (𝓝[>] 0) (𝓝 s0)) :
    Tendsto (fun q : ℝ => (rungLaw m hm).cond (inTime (q * (1 + s q * q ^ 2)) (ray q n)) / (q : ℂ) ^ 8) (𝓝[>] 0) (𝓝 (((3 * (m : ℝ) ^ 2 * ((four m).card : ℝ) ^ 3 / 16 * (s0 ^ 2 - (2 * rungNum m / (m * (four m).card) * split3 n) ^ 2) : ℝ)) : ℂ)) := by
  obtain ⟨n0, n1, n2, n3⟩ := rung_numbers hm
  have r0 : ((four m).card : ℂ) ≠ 0 := by exact_mod_cast four_pos m
  have m0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.pos.ne'
  obtain ⟨h1, h2, h3, h4⟩ := law_meets (rungLaw m hm) (n0.trans n1.symm)
  obtain ⟨u, hu⟩ := forced h1 h2 h3 h4
  -- along the axis, at the speed of light
  have ax := hu ![1, 0, 0] (by simp) (fun _ => 0) 0 tendsto_const_nhds
  have rc : Tendsto (fun q : ℝ => (q : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))); simpa using this
    · filter_upwards [self_mem_nhdsWithin] with q hq
      have hq : 0 < q := hq
      show (q : ℂ) ≠ 0; exact_mod_cast hq.ne'
  have ei := (rung_eight hm).comp rc
  have same : (fun q : ℝ => (rungLaw m hm).cond (inTime (q * (1 + (0 : ℝ) * q ^ 2)) (ray q ![1, 0, 0])) / (q : ℂ) ^ 8) = (fun t : ℂ => (rungLaw m hm).cond (t • inTime 1 ![1, 0, 0]) / t ^ 8) ∘ fun q : ℝ => (q : ℂ) := by
    funext q; show _ / _ = _ / _
    rw [wave_numbers]; simp
  rw [same] at ax
  have eq := tendsto_nhds_unique ax ei
  rw [(split_values (r := √(1 / 2)) (t := √(1 / 3)) (Real.sq_sqrt (by norm_num)) (Real.sq_sqrt (by norm_num))).1] at eq
  have uv : u = 3 / 4 * (four m).card * (rungNum m : ℂ) ^ 2 := by push_cast at eq; linear_combination -144 * eq
  have a := hu n hn s s0 hs
  rw [n0, n2, n3, uv] at a
  convert a using 2
  push_cast; field_simp; ring

/-- **The splitting on each rung.** Take the law of the odd rung `m`. In every direction, if waves of it run at `1 + s q²` with `s` going to `s0`, then `|s0| = 2 |N| / (m r) · split3 n`, `N = rungNum m` the number of the rung and `r` the number of sites of the square grid at the square distance `m`. For `m = 1`, `N = 4` and `r = 8`: Regge's splitting. -/
theorem rung_split {m : ℕ} (hm : Odd m) {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {s : ℝ → ℝ} {s0 : ℝ} (hs : Tendsto s (𝓝[>] 0) (𝓝 s0))
    (w : ∀ᶠ q in 𝓝[>] (0 : ℝ), (rungLaw m hm).Wave (inTime (q * (1 + s q * q ^ 2)) (ray q n))) :
    s0 ^ 2 = (2 * rungNum m / (m * (four m).card) * split3 n) ^ 2 := by
  have b : Tendsto (fun q : ℝ => (rungLaw m hm).cond (inTime (q * (1 + s q * q ^ 2)) (ray q n)) / (q : ℂ) ^ 8) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [w] with q hq
      obtain ⟨E, a, b, c, d⟩ := hq
      rw [(rungLaw m hm).cond_of_wave a b c d, zero_div])
  have z := tendsto_nhds_unique (rung_limit hm hn hs) b
  have z : 3 * (m : ℝ) ^ 2 * ((four m).card : ℝ) ^ 3 / 16 * (s0 ^ 2 - (2 * rungNum m / (m * (four m).card) * split3 n) ^ 2) = 0 := by exact_mod_cast z
  have r0 : (0 : ℝ) < (four m).card := by exact_mod_cast Nat.pos_of_ne_zero (four_pos m)
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm.pos
  exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_left (by positivity))

/-- The sites of the first two odd rungs: 8 and 32. -/
theorem four_first : (four 1).card = 8 ∧ (four 3).card = 32 := by constructor <;> decide +kernel

end RH.WaysJoins
