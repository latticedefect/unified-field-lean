import Vendor.Whole.Dec30.WaysJoins.RungSplit
import Vendor.Whole.Dec30.WaysJoins.RungFrobenius
import Vendor.Whole.Dec30.LeechDesigns.Lehmer

/-!
# Waves on the odd rungs whose number is not 0

Tom, 2026-12-30: "so it doing to be generlizated per rung"; 2026-12-31: "can you read what we have before joining waves on very rung".

**What was there.** `rung_split` says where the waves of the rung `m` can run, and not that there are any. `Law.cond_of_wave`: a wave lies on the condition of its law. `waves_part`: both waves are there under Regge's rule, by a change of sign. The walk at every prime (`Dec25/HurwitzWalk`, and at 3 `Dec26/JitterbugPhase/WalkOnRung.lean`) takes the same steps, the quaternions of one norm, and acts on the forms of one degree; those waves have no wave number and are not these.

* **`Law.wave_iff`**: a law has a wave at `K` exactly where its condition holds, for every law and every four complex numbers `K`.
* **`rung_waves`**: take an odd rung `m` with `N(m) ≠ 0` and a direction in which `split3 n ≠ 0`. For small wave numbers `q` (how small depends on the rung, the direction and `ε`) the law of the rung has a wave within `ε q³` of `q (1 + c q²)` and one within `ε q³` of `q (1 − c q²)`, with `c = rungSplit m n = 2 |N(m)| / (m r(m)) · split3 n`. As everywhere in this folder `q (1 ± c q²)` is the rate in the lattice's own time, `e^{−ω t}`.
* **`waves_without_end`**: so on every odd square rung. `rung_parity`: `N(m)` is 4 times a whole number that is odd exactly when `m` is an odd square, since by `rung_tau` its square is `τ(m)` up to an even number (`RH.LeechDesigns.tauZ_zmod_two`). `first_rungs`: on 1, 3, 5, 7.
* **`first_and_third`**: the law of the third rung has a wave at `K` exactly if that of the first has one there, or the product of the three mean phases is `−1/8`. This holds at every `K`, long waves or short. `third_phase`: the mean phases of the third rung are `2 b c − a` in those of the first, because a unit of one class and a unit of another add up to a unit or a quaternion of norm 3 of the third (`two_units`). `third_rung`: so its condition is that of the first times `64 (1 + 8 a b c)`. **`gravity_on_three`**: where the lattice has a gravitational wave, the third rung has a wave at the same `K`.
* `first_rung_waves`: the law of the first rung has a wave at `K` exactly when the lattice has a gravitational wave there (`wave_iff_cubic`), away from the `K` where all three squares along the crosses are 0. `first_rung`: its condition is 512 times Cayley's cubic.
* `rungSplit_prime`: on a prime rung `c = |N(p)/4| / (p (p + 1)) · split3 n`; for odd `p` that is the shadow of Frobenius, on constantterm/gln's theorems (`split_is_frobenius`).
* `rung_real`: for a real `ω` and real wave numbers the condition of a rung is real, since conjugation of quaternions keeps the rung and exchanges the second and the third class of holes (`bar_star`, `bar_kind`).

**What it teaches.** `a ↦ 2 b c − a` is the move that takes Cayley's cubic to itself when it is made on one of the three; the third rung makes it on all three at once, and the cubic goes over into itself times one factor. That is why the rungs 1 and 3 have the same splitting, `4 · 2/8 = 48 · 2/96`: it is not only the same at small `q`, the waves are at the same places. The strain that goes with the wave is another one (the signs of `N(1)` and `N(3)` are opposite).
The change of sign in `rung_waves` needs a condition that is real, and that is the mirror of the lattice. The 192 quaternions of norm 7 are two halves, each the mirror of the other. The law of one half parts its waves at the order `q²` as well, at `±4.26 split3 n`, but its roots leave the real numbers at a higher order in the two directions tried (computed).

**Triviality check.** `rung_waves` is the limit `rung_limit` with a change of sign on each side of `±c`; on the first rung it is `waves_part` again. `Law.wave_iff` is that a singular matrix has a vector that it sends to 0; it and `Law.on_holes` follow `wave_iff_cubic` and `spread_wave`.
**Not shown.** That `N(m) ≠ 0` on every odd rung. Where it is 0 the two would run together at this order. There is none below 120,000 (computed); it is a question of Lehmer's kind for the form `η(2z)¹²`. That these are the only waves at small `q`. Even rungs. That the law of a rung above 1 comes from an action on lengths.
-/

set_option autoImplicit false

noncomputable section

namespace RH.WaysJoins

open Filter Topology RH.ThesisCh8 ModularFormClass
attribute [-instance] Classical.decEq Classical.propDecidable

/-! ## 1. Where the condition holds there is a wave -/

theorem kind_shift {x : V4} (hx : even4 x) (Y : V4) : kind (x + x + Y) = kind Y := by
  have a : (x + x + Y) 0 % 2 = Y 0 % 2 := by simp only [Pi.add_apply]; omega
  have b : ((x + x + Y) 0 + (x + x + Y) 1 + (x + x + Y) 2 + (x + x + Y) 3) % 4 = (Y 0 + Y 1 + Y 2 + Y 3) % 4 := by
    simp only [Pi.add_apply, even4] at *; omega
  rw [kind, kind, a, b]

/-- The matrix of a law on the three classes of holes. -/
def Law.triple (L : Law) (K : Fin 4 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ := !![L.sum (phase K) none, L.sum (phase K) (some 2), L.sum (phase K) (some 1); L.sum (phase K) (some 2), L.sum (phase K) none, L.sum (phase K) (some 0);
  L.sum (phase K) (some 1), L.sum (phase K) (some 0), L.sum (phase K) none]

theorem Law.triple_det (L : Law) (K : Fin 4 → ℂ) : (L.triple K).det = L.cond K := by
  rw [Matrix.det_fin_three]; simp [Law.triple]; rw [Law.cond]; ring

set_option maxHeartbeats 1000000 in
/-- What a law does with a wave on the holes: three numbers, one for each class. -/
theorem Law.on_holes (L : Law) (K : Fin 4 → ℂ) (B : Fin 3 → ℂ) (c : Fin 3) : ∑ z ∈ L.Z, L.w z * onHoles K B (spine c + z) = phase K (spine c) * (L.triple K).mulVec B c := by
  have term : ∀ z ∈ L.Z, L.w z * onHoles K B (spine c + z) = phase K (spine c) * ((if (if onSite z then none else some (kind z)) = none then L.w z * phase K z else 0) * B c +
      ((if (if onSite z then none else some (kind z)) = some (c + 1) then L.w z * phase K z else 0) * B (c + 2) + (if (if onSite z then none else some (kind z)) = some (c + 2) then L.w z * phase K z else 0) * B (c + 1))) := fun z hz => by
    obtain ⟨s1, s2, s3, -⟩ := point_step c (L.point z hz)
    by_cases o : onSite z
    · obtain ⟨a, b⟩ := s1 o
      rw [onHoles, if_neg a, b, phase_add]; simp only [if_pos o, reduceCtorEq, if_true, if_false, zero_mul, add_zero]; ring
    · simp only [if_neg o, reduceCtorEq, if_false, Option.some.injEq, zero_mul, zero_add]
      by_cases k : kind z = c
      · rw [onHoles, if_pos (s2 o k), k, if_neg (three_classes c).1, if_neg (three_classes c).2.1]; ring
      · obtain ⟨a, b⟩ := s3 o k
        rw [onHoles, if_neg a, b, phase_add]
        rcases (three_classes c).2.2.2.2.2 _ k with d | d
        · rw [d, if_pos rfl, if_neg (three_classes c).2.2.1, (three_classes c).2.2.2.1]; ring
        · rw [d, if_neg (three_classes c).2.2.1.symm, if_pos rfl, (three_classes c).2.2.2.2.1]; ring
  rw [Finset.sum_congr rfl term, ← Finset.mul_sum]; congr 1
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  show L.sum (phase K) none * B c + (L.sum (phase K) (some (c + 1)) * B (c + 2) + L.sum (phase K) (some (c + 2)) * B (c + 1)) = _
  fin_cases c <;> simp [Law.triple, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

/-- **A law has a wave exactly where its condition holds.** -/
theorem Law.wave_iff (L : Law) (K : Fin 4 → ℂ) : L.Wave K ↔ L.cond K = 0 := by
  constructor
  · rintro ⟨E, a, b, c, d⟩; exact L.cond_of_wave a b c d
  · intro h
    rw [← L.triple_det] at h
    obtain ⟨B, B0, hB⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have wave : ∀ {x}, even4 x → ∀ Y, onHoles K B (x + x + Y) = phase K (x + x) * onHoles K B Y := fun {x} hx Y => by
      simp only [onHoles, onSite_add hx, kind_shift hx, phase_add K (x + x) Y]; split_ifs <;> ring
    refine ⟨onHoles K B, wave, fun h => by rw [onHoles, if_pos h], ?_, ?_⟩
    · rintro Y ⟨x, hx, c, rfl⟩
      have : ∀ z ∈ L.Z, L.w z * onHoles K B (x + x + spine c + z) = phase K (x + x) * (L.w z * onHoles K B (spine c + z)) := fun z _ => by rw [add_assoc, wave hx]; ring
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, L.on_holes, hB]; simp
    · obtain ⟨c, hc⟩ := Function.ne_iff.1 B0
      have z0 : even4 0 := by simp [even4]
      refine ⟨spine c, ⟨0, z0, c, by simp⟩, ?_⟩
      have := kind_spine z0 c
      simp only [add_zero, zero_add] at this
      rw [onHoles, if_neg this.2, this.1]; exact mul_ne_zero hc (phase_ne _ _)

/-! ## 2. The first rung is Regge's -/

theorem star_one : ∀ d : Fin 3, (star 1).filter (fun z => kind z = d) = eight d := by decide +kernel

/-- On the first rung the condition is Cayley's cubic in the mean phases, 512 times. -/
theorem first_rung (K : Fin 4 → ℂ) : (rungLaw 1 odd_one).cond K = 512 * cayley (meanPhase K 0) (meanPhase K 1) (meanPhase K 2) := by
  have s : ∀ d, (rungLaw 1 odd_one).sum (phase K) (some d) = 8 * meanPhase K d := fun d => by
    rw [rung_sum, if_neg (by simp), zero_add]; simp only [Option.some.injEq]
    rw [← Finset.sum_filter, star_one, meanPhase]; ring
  have n : (rungLaw 1 odd_one).sum (phase K) none = 8 := by
    rw [rung_sum, if_pos rfl, four_first.1, phase_zero]; simp
  rw [Law.cond, s, s, s, n, cayley]; ring

/-- **The first rung has a wave exactly where the lattice has a gravitational wave**: where the square of the wave number is not 0 along every cross, the law of the first rung has a wave at `K` exactly if the lengths of the links have one there that solves the equation of empty space and strains a cell. -/
theorem first_rung_waves {K : Fin 4 → ℂ} (hK : ∃ k, along K k ≠ 0) : (rungLaw 1 odd_one).Wave K ↔ ∃ ψ, IsWave K ψ ∧ BothWays ψ ∧ Vacuum ψ ∧ Strained ψ := by
  rw [Law.wave_iff, first_rung, wave_iff_cubic hK]; simp

/-- The quaternions of norm 3 of one class, in a small box. -/
def three (d : Fin 3) : Finset V4 := (Fintype.piFinset fun _ => Finset.Icc (-3 : ℤ) 3).filter fun z => (z 0 % 2 = z 1 % 2 ∧ z 1 % 2 = z 2 % 2 ∧ z 2 % 2 = z 3 % 2) ∧ z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 12 ∧ kind z = d

theorem star_three (d : Fin 3) : (star 3).filter (fun z => kind z = d) = three d := by
  ext z
  rw [Finset.mem_filter, mem_star, three, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨p, n⟩, k⟩
    have n : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 = 12 := by rw [n]; norm_num
    refine ⟨fun i => Finset.mem_Icc.2 ?_, p, n, k⟩
    have b : z i ^ 2 ≤ 12 := by fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)]
    constructor <;> nlinarith
  · rintro ⟨-, p, n, k⟩
    exact ⟨⟨p, by rw [n]; norm_num⟩, k⟩

/-- **A unit of one class and a unit of another add up to a unit of the third, four times each, or to a quaternion of norm 3 of the third, once each.** -/
theorem two_units : ∀ d : Fin 3, ((eight (d + 1) ×ˢ eight (d + 2)).image fun p => p.1 + p.2) = three d ∪ eight d ∧ Disjoint (three d) (eight d) ∧
    (∀ b ∈ three d, ((eight (d + 1) ×ˢ eight (d + 2)).filter fun p => p.1 + p.2 = b).card = 1) ∧ ∀ b ∈ eight d, ((eight (d + 1) ×ˢ eight (d + 2)).filter fun p => p.1 + p.2 = b).card = 4 := by decide +kernel

/-- **The mean phases of the third rung**: `2 b c − a` in the three mean phases of the first. -/
theorem third_phase (K : Fin 4 → ℂ) (d : Fin 3) : (rungLaw 3 (by decide)).sum (phase K) (some d) = 32 * (2 * meanPhase K (d + 1) * meanPhase K (d + 2) - meanPhase K d) := by
  obtain ⟨im, dj, one, four⟩ := two_units d
  rw [rung_sum, if_neg (by simp), zero_add]; simp only [Option.some.injEq]
  rw [← Finset.sum_filter, star_three]
  have p : ∑ q ∈ eight (d + 1) ×ˢ eight (d + 2), phase K (q.1 + q.2) = (∑ z ∈ eight (d + 1), phase K z) * ∑ z ∈ eight (d + 2), phase K z := by
    rw [Finset.sum_mul_sum, Finset.sum_product]; exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => phase_add K x y
  have c := Finset.sum_comp (s := eight (d + 1) ×ˢ eight (d + 2)) (phase K) fun q => q.1 + q.2
  rw [p, im, Finset.sum_union dj] at c
  have e1 := Finset.sum_congr (rfl : three d = three d) fun b hb => show ((eight (d + 1) ×ˢ eight (d + 2)).filter fun p => p.1 + p.2 = b).card • phase K b = phase K b by rw [one b hb, one_smul]
  have e2 := Finset.sum_congr (rfl : eight d = eight d) fun b hb => show ((eight (d + 1) ×ˢ eight (d + 2)).filter fun p => p.1 + p.2 = b).card • phase K b = 4 * phase K b by rw [four b hb, nsmul_eq_mul]; norm_num
  rw [← Finset.mul_sum] at e2
  have c := c.trans (congrArg₂ (· + ·) e1 e2)
  simp only [meanPhase]; linear_combination -c

/-- **The condition of the third rung is that of the first, times one factor.** -/
theorem third_rung (K : Fin 4 → ℂ) : (rungLaw 3 (by decide)).cond K = 64 * (1 + 8 * meanPhase K 0 * meanPhase K 1 * meanPhase K 2) * (rungLaw 1 odd_one).cond K := by
  have n : (rungLaw 3 (by decide)).sum (phase K) none = 32 := by
    rw [rung_sum, if_pos rfl, four_first.2, phase_zero]; simp
  have s0 := third_phase K 0; have s1 := third_phase K 1; have s2 := third_phase K 2
  rw [show (0 : Fin 3) + 1 = 1 by decide, show (0 : Fin 3) + 2 = 2 by decide] at s0
  rw [show (1 : Fin 3) + 1 = 2 by decide, show (1 : Fin 3) + 2 = 0 by decide] at s1
  rw [show (2 : Fin 3) + 1 = 0 by decide, show (2 : Fin 3) + 2 = 1 by decide] at s2
  rw [Law.cond, s0, s1, s2, n, first_rung, cayley]; ring

/-- **Every wave of the first rung is one of the third**, at the same `K`, long or short. The third has others only where the product of the three mean phases is `−1/8`. -/
theorem first_and_third (K : Fin 4 → ℂ) : (rungLaw 3 (by decide)).Wave K ↔ (rungLaw 1 odd_one).Wave K ∨ meanPhase K 0 * meanPhase K 1 * meanPhase K 2 = -1 / 8 := by
  rw [Law.wave_iff, Law.wave_iff, third_rung, mul_eq_zero, mul_eq_zero, or_comm]
  refine or_congr Iff.rfl ⟨fun h => ?_, fun h => Or.inr ?_⟩
  · linear_combination (h.resolve_left (by norm_num)) / 8
  · linear_combination 8 * h

/-- **Where the lattice has a gravitational wave, the third rung has a wave** at the same `K`, whatever its length. -/
theorem gravity_on_three {K : Fin 4 → ℂ} {ψ : V4 → V4 → ℂ} (w : IsWave K ψ) (v : Vacuum ψ) (s : Strained ψ) : (rungLaw 3 (by decide)).Wave K :=
  (first_and_third K).2 (Or.inl ((Law.wave_iff _ _).2 (by rw [first_rung, cubic_of_wave w v s, mul_zero])))

/-! ## 3. On a rung the condition is real for a wave in time -/

/-- Space turned over: conjugation of quaternions. -/
def bar (z : V4) : V4 := ![z 0, -z 1, -z 2, -z 3]

theorem bar_bar (z : V4) : bar (bar z) = z := by funext i; fin_cases i <;> simp [bar]

theorem bar_star {m : ℕ} {z : V4} (hz : z ∈ star m) : bar z ∈ star m := by
  obtain ⟨⟨p1, p2, p3⟩, n⟩ := mem_star.1 hz
  refine mem_star.2 ⟨?_, ?_⟩
  · show z 0 % 2 = -z 1 % 2 ∧ -z 1 % 2 = -z 2 % 2 ∧ -z 2 % 2 = -z 3 % 2; omega
  · show z 0 ^ 2 + (-z 1) ^ 2 + (-z 2) ^ 2 + (-z 3) ^ 2 = 4 * m; rw [neg_sq, neg_sq, neg_sq]; exact n

theorem bar_kind {z : V4} (hz : isPoint z) : kind (bar z) = -kind z := by
  obtain ⟨p1, p2, p3⟩ := hz
  have e : kind (bar z) = if z 0 % 2 = 0 then 0 else if (z 0 + -z 1 + -z 2 + -z 3) % 4 = 0 then 1 else 2 := rfl
  rw [e, kind]
  by_cases p : z 0 % 2 = 0
  · rw [if_pos p, if_pos p]; decide
  · rw [if_neg p, if_neg p]
    by_cases q : (z 0 + z 1 + z 2 + z 3) % 4 = 0
    · rw [if_pos q, if_neg (by omega)]; decide
    · rw [if_neg q, if_pos (by omega)]; decide

theorem conj_phase (ω : ℝ) (k : Fin 3 → ℝ) (z : V4) : (starRingEnd ℂ) (phase (inTime ω k) z) = phase (inTime ω k) (bar z) := by
  rw [phase, phase, ← Complex.exp_conj]; congr 1
  simp only [Fin.sum_univ_four, inTime, bar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul, map_add, map_div₀, Complex.conj_I, Complex.conj_ofReal, map_intCast, map_ofNat]
  push_cast; ring

theorem conj_sum {m : ℕ} (hm : Odd m) (ω : ℝ) (k : Fin 3 → ℝ) (d : Fin 3) : (starRingEnd ℂ) ((rungLaw m hm).sum (phase (inTime ω k)) (some d)) = (rungLaw m hm).sum (phase (inTime ω k)) (some (-d)) := by
  rw [rung_sum, rung_sum, if_neg (by simp), if_neg (by simp), zero_add, zero_add, map_sum]; simp only [Option.some.injEq]
  refine Finset.sum_nbij' bar bar (fun z hz => bar_star hz) (fun z hz => bar_star hz) (fun z _ => bar_bar z) (fun z _ => bar_bar z) fun z hz => ?_
  rw [bar_kind (mem_star.1 hz).1]; simp only [neg_inj]
  split_ifs
  · exact conj_phase ω k z
  · exact map_zero _

/-- **For a real frequency and real wave numbers the condition of a rung is real.** -/
theorem rung_real {m : ℕ} (hm : Odd m) (ω : ℝ) (k : Fin 3 → ℝ) : ((rungLaw m hm).cond (inTime ω k)).im = 0 := by
  rw [← Complex.conj_eq_iff_im]
  have n : (rungLaw m hm).sum (phase (inTime ω k)) none = (four m).card := by rw [rung_sum, if_pos rfl, phase_zero]; simp
  have c := conj_sum hm ω k
  have c0 := c 0; have c1 := c 1; have c2 := c 2
  rw [show -(0 : Fin 3) = 0 by decide] at c0; rw [show -(1 : Fin 3) = 2 by decide] at c1; rw [show -(2 : Fin 3) = 1 by decide] at c2
  rw [Law.cond, n]; simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, Complex.conj_natCast, c0, c1, c2]; ring

theorem rung_cont {m : ℕ} (hm : Odd m) (q : ℝ) (n : Fin 3 → ℝ) : Continuous fun s : ℝ => (rungLaw m hm).cond (inTime (q * (1 + s * q ^ 2)) (ray q n)) := by
  have p : ∀ z : V4, Continuous fun s : ℝ => phase (inTime (q * (1 + s * q ^ 2)) (ray q n)) z := fun z => by
    simp only [phase, Fin.sum_univ_four, inTime, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; fun_prop
  have s : ∀ d, Continuous fun s : ℝ => (rungLaw m hm).sum (phase (inTime (q * (1 + s * q ^ 2)) (ray q n))) d := fun d => by
    simp only [rung_sum]
    refine Continuous.add ?_ (continuous_finsetSum _ fun z _ => ?_) <;> split_ifs
    · exact continuous_const.mul (p 0)
    · exact continuous_const
    · exact p z
    · exact continuous_const
  simp only [Law.cond]
  exact (((s none).pow 3).sub ((s none).mul ((((s (some 0)).pow 2).add ((s (some 1)).pow 2)).add ((s (some 2)).pow 2)))).add (((continuous_const.mul (s (some 0))).mul (s (some 1))).mul (s (some 2)))

/-! ## 4. The two waves -/

/-- The splitting on the rung `m` in the direction `n`. -/
def rungSplit (m : ℕ) (n : Fin 3 → ℝ) : ℝ := 2 * |(rungNum m : ℝ)| / (m * (four m).card) * split3 n

/-- **On every odd rung whose number is not 0 both waves are there.** Take the law of the rung `m`, `N(m) ≠ 0`, and a direction `n` in which `split3 n` is not 0, and let `c = 2 |N(m)| / (m r(m)) · split3 n`. Whatever `ε` is, for every small enough wave number `q` the law has a wave with a frequency within `ε q³` of `q (1 + c q²)`, and one within `ε q³` of `q (1 − c q²)`. -/
theorem rung_waves {m : ℕ} (hm : Odd m) (hN : rungNum m ≠ 0) {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hc : 0 < split3 n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ ω, |ω - q * (1 + σ * rungSplit m n * q ^ 2)| ≤ ε * q ^ 3 ∧ (rungLaw m hm).Wave (inTime ω (ray q n)) := by
  have r0 : (0 : ℝ) < (four m).card := by exact_mod_cast Nat.pos_of_ne_zero (four_pos m)
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm.pos
  have N0 : 0 < |(rungNum m : ℝ)| := abs_pos.2 (by exact_mod_cast hN)
  have c0 : 0 < rungSplit m n := by unfold rungSplit; positivity
  set c := rungSplit m n with hcd
  have c2 : (2 * rungNum m / (m * (four m).card) * split3 n) ^ 2 = c ^ 2 := by
    rw [hcd, rungSplit, mul_pow, mul_pow, div_pow, div_pow, mul_pow, mul_pow, mul_pow, sq_abs]
  set A : ℝ := 3 * (m : ℝ) ^ 2 * ((four m).card : ℝ) ^ 3 / 16 with hA
  have A0 : 0 < A := by positivity
  set e := min ε (c / 2) with he
  have e0 : 0 < e := lt_min hε (by linarith)
  have e1 : e ≤ ε := min_le_left _ _
  have e2 : e ≤ c / 2 := min_le_right _ _
  let P : ℝ → ℝ → ℝ := fun q s => ((rungLaw m hm).cond (inTime (q * (1 + s * q ^ 2)) (ray q n))).re
  -- the sign of the condition at a fixed `s`, for small wave numbers
  have lim : ∀ s : ℝ, Tendsto (fun q => P q s / q ^ 8) (𝓝[>] 0) (𝓝 (A * (s ^ 2 - c ^ 2))) := fun s => by
    have h := rung_limit hm hn (s := fun _ => s) (s0 := s) tendsto_const_nhds
    rw [c2] at h
    have h := (Complex.continuous_re.tendsto _).comp h
    rw [Complex.ofReal_re] at h
    refine h.congr fun q => ?_
    show (_ / (q : ℂ) ^ 8).re = _
    rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
  have neg : ∀ s : ℝ, s ^ 2 < c ^ 2 → ∀ᶠ q in 𝓝[>] (0 : ℝ), P q s < 0 := fun s h => by
    filter_upwards [(lim s).eventually (Iio_mem_nhds (show A * (s ^ 2 - c ^ 2) < 0 by nlinarith)), self_mem_nhdsWithin] with q h1 h2
    have h2 : 0 < q := h2
    by_contra g; push Not at g
    exact absurd h1 (not_lt.2 (div_nonneg g (by positivity)))
  have pos : ∀ s : ℝ, c ^ 2 < s ^ 2 → ∀ᶠ q in 𝓝[>] (0 : ℝ), 0 < P q s := fun s h => by
    filter_upwards [(lim s).eventually (Ioi_mem_nhds (show 0 < A * (s ^ 2 - c ^ 2) by nlinarith)), self_mem_nhdsWithin] with q h1 h2
    have h2 : 0 < q := h2
    by_contra g; push Not at g
    exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg g (by positivity)))
  have in2 : (c - e) ^ 2 < c ^ 2 := by nlinarith
  have out2 : c ^ 2 < (c + e) ^ 2 := by nlinarith
  filter_upwards [neg (1 * (c - e)) (by rwa [one_mul]), neg (-1 * (c - e)) (by rw [neg_one_mul, neg_sq]; exact in2), pos (1 * (c + e)) (by rwa [one_mul]), pos (-1 * (c + e)) (by rw [neg_one_mul, neg_sq]; exact out2), self_mem_nhdsWithin] with q a1 a2 b1 b2 hq σ hσ
  have hq : 0 < q := hq
  have lo : P q (σ * (c - e)) < 0 := by rcases hσ with rfl | rfl; exacts [a1, a2]
  have hi : 0 < P q (σ * (c + e)) := by rcases hσ with rfl | rfl; exacts [b1, b2]
  have σa : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have cont : Continuous fun r : ℝ => P q (σ * r) := Complex.continuous_re.comp ((rung_cont hm q n).comp (continuous_const.mul continuous_id))
  obtain ⟨r, ⟨r1, r2⟩, z⟩ := intermediate_value_Icc (show c - e ≤ c + e by linarith) cont.continuousOn ⟨lo.le, hi.le⟩
  refine ⟨q * (1 + σ * r * q ^ 2), ?_, (Law.wave_iff _ _).2 (Complex.ext z (rung_real hm _ _))⟩
  rw [show q * (1 + σ * r * q ^ 2) - q * (1 + σ * c * q ^ 2) = σ * (r - c) * q ^ 3 by ring, abs_mul, abs_mul, σa, one_mul, abs_of_pos (pow_pos hq 3)]
  exact mul_le_mul_of_nonneg_right ((abs_le.2 ⟨by linarith, by linarith⟩ : |r - c| ≤ e).trans e1) (by positivity)

/-- **On the rungs 1, 3, 5, 7 the numbers are `4, −48, 216, −352`, so both waves are there.** -/
theorem first_rungs {m : ℕ} (h : m = 1 ∨ m = 3 ∨ m = 5 ∨ m = 7) : ∃ hm : Odd m, ∀ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 → 0 < split3 n → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ ω, |ω - q * (1 + σ * rungSplit m n * q ^ 2)| ≤ ε * q ^ 3 ∧ (rungLaw m hm).Wave (inTime ω (ray q n)) := by
  obtain ⟨r1, -, r3, -, r5, -, r7⟩ := rung_first
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨odd_one, fun n hn hc ε hε => rung_waves _ (by rw [r1]; norm_num) hn hc hε⟩
  · exact ⟨by decide, fun n hn hc ε hε => rung_waves _ (by rw [r3]; norm_num) hn hc hε⟩
  · exact ⟨by decide, fun n hn hc ε hε => rung_waves _ (by rw [r5]; norm_num) hn hc hε⟩
  · exact ⟨by decide, fun n hn hc ε hε => rung_waves _ (by rw [r7]; norm_num) hn hc hε⟩

/-! ## 5. Rungs without end -/

/-- A quarter turn in the first two numbers. -/
def quarter (a : V4) : V4 := ![-a 1, a 0, a 2, a 3]

/-- **The number of a rung is a multiple of 4**: a quarter turn in the first two numbers keeps the sum, and moves every site but those where both are 0. -/
theorem rung_four (m : ℕ) : ∃ M : ℤ, rungNum m = 4 * M := by
  let f : V4 → ℤ := fun a => a 0 ^ 4 - 6 * a 0 ^ 2 * a 1 ^ 2 + a 1 ^ 4
  let q1 : V4 → Prop := fun a => 0 < a 0 ∧ 0 ≤ a 1
  have dq : DecidablePred q1 := fun a => by unfold q1; infer_instance
  have turn : ∀ P : V4 → Prop, ∀ [DecidablePred P], ∑ a ∈ four m, (if P (quarter a) then f a else 0) = ∑ a ∈ four m, if P a then f a else 0 := fun P _ => by
    refine Finset.sum_nbij' quarter (fun a => ![a 1, -a 0, a 2, a 3]) (fun a ha => ?_) (fun a ha => ?_) (fun a _ => ?_) (fun a _ => ?_) (fun a _ => ?_)
    · have := mem_four.1 ha; exact mem_four.2 (by show (-a 1) ^ 2 + a 0 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = m; rw [neg_sq]; linarith)
    · have := mem_four.1 ha; exact mem_four.2 (by show a 1 ^ 2 + (-a 0) ^ 2 + a 2 ^ 2 + a 3 ^ 2 = m; rw [neg_sq]; linarith)
    · funext i; fin_cases i <;> simp [quarter]
    · funext i; fin_cases i <;> simp [quarter]
    · have : f (quarter a) = f a := by simp only [f, quarter, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
      rw [this]
  have t1 := turn q1; have t2 := turn (fun a => q1 (quarter a)); have t3 := turn (fun a => q1 (quarter (quarter a)))
  refine ⟨∑ a ∈ four m, if q1 a then f a else 0, ?_⟩
  have s : rungNum m = ∑ a ∈ four m, ((if q1 a then f a else 0) + (if q1 (quarter a) then f a else 0) + (if q1 (quarter (quarter a)) then f a else 0) + if q1 (quarter (quarter (quarter a))) then f a else 0) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    show f a = _
    simp only [q1, quarter, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg]
    by_cases z : a 0 = 0 ∧ a 1 = 0
    · simp [f, z.1, z.2]
    · generalize f a = F
      split_ifs <;> omega
  rw [s, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, t3, t2, t1]; ring

/-- **A quarter of the number is odd exactly on the odd squares**: by `rung_tau` its square is `τ(m)` up to an even number, and `τ(m)` is odd exactly there (`RH.LeechDesigns.tauZ_zmod_two`). -/
theorem rung_parity (m : ℕ) : ∃ M : ℤ, rungNum m = 4 * M ∧ ((M : ZMod 2) = if Odd m ∧ IsSquare m then 1 else 0) := by
  choose M hM using rung_four
  refine ⟨M m, hM m, ?_⟩
  have t : ∑ i ∈ Finset.range (2 * m + 1), M i * M (2 * m - i) = RH.RamanujanBlock.tauZ m := by
    have h := rung_tau (2 * m)
    rw [if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m two_pos, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, RH.RamanujanBlock.tau_eq_tauZ] at h
    simp only [hM] at h
    have h : ((16 * ∑ i ∈ Finset.range (2 * m + 1), M i * M (2 * m - i) : ℤ) : ℂ) = ((16 * RH.RamanujanBlock.tauZ m : ℤ) : ℂ) := by
      push_cast at h ⊢; rw [← h, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have h := Int.cast_inj.1 h; linarith
  have c := congrArg (Int.cast : ℤ → ZMod 2) t
  rw [RH.LeechDesigns.tauZ_zmod_two, Int.cast_sum] at c
  rw [← c]
  -- the two halves of the sum cancel, and the middle is left
  have mid : ∑ i ∈ Finset.range (2 * m + 1), ((M i * M (2 * m - i) : ℤ) : ZMod 2) = ((M m * M (2 * m - m) : ℤ) : ZMod 2) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.2 (show m < 2 * m + 1 by omega))]
    rw [Finset.sum_involution (fun i _ => 2 * m - i), zero_add]
    · intro i hi
      have := Finset.mem_range.1 (Finset.mem_of_mem_erase hi)
      rw [show 2 * m - (2 * m - i) = i by omega, mul_comm (M (2 * m - i))]; exact CharTwo.add_self_eq_zero _
    · intro i hi _ e
      have := Finset.mem_range.1 (Finset.mem_of_mem_erase hi)
      exact (Finset.ne_of_mem_erase hi) (by omega)
    · intro i hi
      have := Finset.mem_range.1 (Finset.mem_of_mem_erase hi); have := Finset.ne_of_mem_erase hi
      exact Finset.mem_erase.2 ⟨by omega, Finset.mem_range.2 (by omega)⟩
    · intro i hi
      have := Finset.mem_range.1 (Finset.mem_of_mem_erase hi); omega
  rw [mid, show 2 * m - m = m by omega]; push_cast
  generalize (M m : ZMod 2) = x; revert x; decide

/-- On an odd square rung the number is not 0. -/
theorem square_rung {k : ℕ} (hk : Odd k) : rungNum (k ^ 2) ≠ 0 := fun z => by
  obtain ⟨M, h, p⟩ := rung_parity (k ^ 2)
  rw [if_pos ⟨hk.pow, k, sq k⟩] at p
  have : M = 0 := by omega
  rw [this] at p; exact absurd p (by decide)

/-- **There are rungs without end with both waves**: all the odd squares. -/
theorem waves_without_end {k : ℕ} (hk : Odd k) {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (hc : 0 < split3 n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝[>] (0 : ℝ), ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∃ ω, |ω - q * (1 + σ * rungSplit (k ^ 2) n * q ^ 2)| ≤ ε * q ^ 3 ∧ (rungLaw (k ^ 2) hk.pow).Wave (inTime ω (ray q n)) :=
  rung_waves _ (square_rung hk) hn hc hε

/-- On a prime rung the splitting is `|N(p)/4| / (p (p + 1))` times that of the first rung. -/
theorem rungSplit_prime {p : ℕ} (hp : p.Prime) (n : Fin 3 → ℝ) : rungSplit p n = |(rungNum p : ℝ) / 4| / (p * (p + 1)) * split3 n := by
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rw [rungSplit, four_prime hp, abs_div, show |(4 : ℝ)| = 4 by norm_num]; push_cast; congr 1; field_simp; ring

end RH.WaysJoins
